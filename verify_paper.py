"""Check paper_data.tex against the probe archives, then rebuild and replay Lean.
Run with Python 3 from any directory. --write-data regenerates the numerical
LaTeX before running the same checks. Typeset with latexmk -pdf main.tex.
"""

import argparse
import hashlib
import json
import math
import os
import re
import shutil
import statistics
import subprocess
import tempfile
from decimal import Decimal, localcontext
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE
VOLUMES = [1536, 3072, 6048, 9600, 12288]
PINS = {
    "AstraPRXMobilityEdgeAndAnomalyPower1011": "1f85eea3ab86323c523c83dbcd82dcc0d33fe889476f47c0cb403e4a32e60a33",
    "AstraEndgamePhysicsWeylAdmissible1005": "eee5fa51dd4518a89f9d7a9bd9841adb143f40a51725fba00da4f55636336b3a",
    "AstraCDTSpin4KramersLuscher976": "2a51b224c512137fe226705822042828d77b655e0814e991a6d767f8de98403b",
    "AstraEndgameKramersLichnerowiczBloch986": "7168512f8ecab4fdba0d96dcdd6f50125c1702833be97f81b82c3afa945833e7",
    "AstraBlochAshtekarAdelic988": "d9c3241e1681fcc728829a7db1f484dd1073ba80beb8fa3631aca283d8d87cd4",
    "AstraSkyrmionFermionBound992": "12a71415b2f58e460d87057bb195dc458164f6eb43d1ee4df519093b7c78f575",
}


from observations import read

def check(test, message):
    if not test:
        raise ValueError(message)


def decimal(x, places):
    return f"{x:.{places}f}"


def scientific(x):
    mantissa, exponent = f"{x:.2e}".split("e")
    return rf"${mantissa}\times10^{{{int(exponent)}}}$"


def table(columns, rows):
    return "\n".join(
        [
            r"\begin{tabular}{" + "r" * len(columns) + r"}\toprule",
            " & ".join(columns) + r" \\ \midrule",
            *[" & ".join(map(str, row)) + r" \\" for row in rows],
            r"\bottomrule\end{tabular}",
        ]
    )


def series(style, points):
    return (
        r"\addplot+["
        + style
        + "] coordinates {"
        + " ".join(f"({x:.12g},{y:.12g})" for x, y in points)
        + "};"
    )


def probe_1005_tables():
    photon, curvature, locality, phase = [], [], [], []
    for n in (0, 1536, 6048, 12288):
        g = read(1005, f"gravity_{n}")
        volume = g["N4"]
        r = g["result"]
        speeds = r["photon"]["c_eff_squared"]
        photon.append([volume, g["args"]["slices"], *(decimal(x, 6) for x in speeds)])
        if n == 0:
            reference = r["rational_control"]["speed_squared"]
            check(
                reference == 3 and all(abs(x - reference) < 1e-12 for x in speeds),
                "flat control",
            )
            continue
        gauge = read(1005, f"gauge_{n}")
        previous = read(988, f"photon_{n}")
        check(
            gauge["N4"] == volume == n
            and gauge["sha256"] == g["sha256"] == previous["source_sha256"],
            "1005 geometry",
        )
        check(
            all(
                abs(x - y) < 1e-12
                for x, y in zip(speeds, previous["result"]["cup_speeds"], strict=True)
            ),
            "time cup",
        )
        for key, sign in [("plus", "$+$"), ("minus", "$-$")]:
            arm = r[key]
            ratios = []
            for channel in ("weyl_ipr", "scalar_ipr"):
                uv, ir = [
                    statistics.mean(v[channel] for v in arm[band])
                    for band in ("polar_uv", "polar_ir")
                ]
                ratio = arm["polar_uv_over_ir"][channel]
                check(abs(uv / ir - ratio) < 1e-10 and ratio > 1, "channel IPR")
                ratios.append(decimal(ratio, 2))
            check(arm["negative_gram_modes"] == 0, "Gram positivity")
            curvature.append(
                [
                    volume,
                    sign,
                    *ratios,
                    decimal(min(arm["bands"]["ir"]["levels"]), 5),
                    arm["negative_gram_modes"],
                ]
            )
        experiment = gauge["result"]
        check(
            experiment["fit_distances"] == [2, 9]
            and experiment["source"] == 0
            and experiment["M0"] == 1,
            "locality fit protocol",
        )
        settings = experiment["rows"]
        color = [v["phases"]["color"] for v in settings]
        for a, b in zip(color, color[1:]):
            check(abs(a["arg8"] / b["arg8"] - 4) < 0.02, "eight-plet halving")
        if n == 1536:
            check(
                decimal(color[0]["arg16"] / color[1]["arg16"], 1) == "15.8",
                "resolved first full-generation halving",
            )
        check([v["eps"] for v in settings] == [1, 0.5, 0.25, 0.125], "field sequence")
        for row in settings:
            check(
                max(row["plaquettes"].values()) == row["max_plaquette_norm"] < 1 / 30,
                "plaquette cut",
            )
            if row["eps"] == 1:
                check(
                    min(v["H2_min"] for v in row["sectors"].values())
                    == row["H2_min"]
                    > 0,
                    "Wilson gap",
                )
            c = row["phases"]["color"]
            if n != 1536:
                check(c["arg16"] < c["order_sensitivity16"], "phase resolution")
            phase.append(
                [
                    volume,
                    row["eps"],
                    *(
                        scientific(c[k])
                        for k in ("arg8", "arg16", "order_sensitivity16")
                    ),
                ]
            )
        strongest = settings[0]
        locality.append(
            [
                volume,
                *(
                    decimal(strongest[k], digits)
                    for k, digits in [
                        ("max_plaquette_norm", 9),
                        ("H2_min", 10),
                        ("nu", 6),
                        ("fit_r2", 5),
                    ]
                ),
            ]
        )
    return {
        "TimeCupRows": table(
            [r"$N_4$", "$T$", "$c_1^2$", "$c_2^2$", "$c_3^2$"], photon
        ),
        "CurvatureRows": table(
            [
                r"$N_4$",
                "Chirality",
                "$R_{2}$",
                "$R_{0}$",
                r"$\lambda_{\min}$",
                "$n_{-}$",
            ],
            curvature,
        ),
        "LocalityRows": table(
            [r"$N_4$", r"$\max\|1-U_p\|$", r"$\min\lambda(H_W^2)$", r"$\nu$", "$R^2$"],
            locality,
        ),
        "ColorRows": table(
            [
                r"$N_4$",
                r"$\epsilon$",
                r"$|\phi_8|$",
                r"$|\phi_{16}|$",
                r"$\delta_{16}$",
            ],
            phase,
        ),
    }


def fit_power(x, y):
    return statistics.linear_regression(x, [math.log(abs(v)) for v in y]).slope


def estimate(values, places, *, source_sd=False):
    spread = statistics.stdev(values)
    if not source_sd:
        # The delete-one jackknife SE of a mean equals the sample SD / sqrt(n).
        spread /= math.sqrt(len(values))
    return rf"${statistics.mean(values):.{places}f}\pm{spread:.{places}f}$"


def phases_from_traces(row):
    """Independently interpolate the archived high-order traces in charge squared."""
    with localcontext() as context:
        context.prec = 60
        nodes = [Decimal(str(k)) ** 2 for k in row["charges"]]
        traces = [Decimal(str(pair[-1])) for pair in row["traces"]]

        def at_charge(k):
            return sum(
                trace * math.prod((k * k - b) / (a - b) for b in nodes if b != a)
                for a, trace in zip(nodes, traces, strict=True)
            )

        one, three, five = map(at_charge, (1, 3, 5))
        return [math.tau * float(v) for v in (three - one, 3 * three - 2 * one - five)]


def probe_1011_tables():
    sites, photon, powers = [], [], []
    for n in (1536, 6048, 12288):
        local = read(1011, f"locality_{n}")
        spectrum = read(1011, f"spectrum_{n}")
        generation = read(1011, f"generation_{n}")
        check(
            local["primal_sha256"]
            == spectrum["primal_sha256"]
            == generation["primal_sha256"],
            "1011 archived mesh",
        )
        window = local["fit_distances"]
        check(
            window == list(range(2, 10))
            and len(set(local["sites"])) == 4
            and local["sites"][0] == 0,
            "source design",
        )
        decay = [
            -fit_power(window, [shell[d] for d in window]) for shell in local["shells"]
        ]
        baseline = read(1005, f"gauge_{n}")["result"]["rows"][0]
        check(
            len(decay) == 4
            and abs(decay[0] - baseline["nu"]) < 1e-8
            and all(
                abs(v - w) < 1e-12 for v, w in zip(decay, local["nu"], strict=True)
            ),
            "multisource fits",
        )
        ground = generation["lowest12"][0]
        check(
            ground["charge_abs"] == spectrum["charge"] == 6
            and abs(ground["H2"] - baseline["H2_min"]) < 1e-8,
            "ground mode",
        )
        bulk_ipr = spectrum["bands"]["bulk"]["ipr"]
        check(
            len(bulk_ipr) == 12 and spectrum["bands"]["bulk"]["shift"] == 2, "bulk band"
        )
        effective = 1 / ground["ipr"]
        fraction = effective / n
        bulk = statistics.mean(1 / (n * x) for x in bulk_ipr)
        sites.append(
            [
                n,
                estimate(decay, 3, source_sd=True),
                decimal(ground["H2"], 6),
                round(effective),
                decimal(fraction, 3),
                decimal(bulk, 3),
            ]
        )
    controls = read(1011, "controls")
    seeds = set()
    for n, slices in ((1536, 4), (3750, 5)):
        early, late, slopes = [], [], []
        for i in range(6):
            chain = read(1011, f"ensemble_{n}_{i}")
            args = chain["args"]
            check(
                args["seed"] not in seeds
                and args["slices"] == slices
                and chain["matched_sweep"] >= args["snapshot_after"] == 4000,
                "primary chain",
            )
            seeds.add(args["seed"])
            (paired,) = [v for v in controls["later"] if (v["N4"], v["i"]) == (n, i)]
            check(
                paired["seed"] == args["seed"] and paired["matched_sweep"] >= 8000,
                "paired chain",
            )
            early.append(chain["c2_per_pol"][1])
            late.append(paired["per_pol"][1])
            rows = chain["phase"]["rows"]
            strengths = [r["eps"] for r in rows]
            check(strengths == [1, 0.707, 0.5, 0.354, 0.25], "field strengths")
            for row in rows:
                for calculated, archived in zip(
                    phases_from_traces(row), row["reconstructed"], strict=True
                ):
                    check(
                        math.isclose(calculated, archived, rel_tol=1e-8),
                        "independent trace interpolation",
                    )
            exponents = []
            for j, power in enumerate((2, 4)):
                phase = [r["reconstructed"][j] for r in rows]
                alpha = fit_power(list(map(math.log, strengths)), phase)
                check(
                    abs(alpha - chain["phase"]["alpha"][j]) < 1e-10
                    and abs(alpha - power) < 0.01
                    and all(
                        abs(v) > 10 * r["sensitivity"][j] for v, r in zip(phase, rows)
                    ),
                    "individual power and sensitivity",
                )
                exponents.append(alpha)
            slopes.append(exponents)
            if i == 0:
                direct = read(1011, f"difference_{n}_{i}")
                check(
                    direct["primal_sha256"] == chain["primal_sha256"], "endpoint mesh"
                )
                for point, row in zip(direct["rows"], (rows[0], rows[-1]), strict=True):
                    check(
                        point["eps"] == row["eps"]
                        and abs(point["phases"][-1][1] / row["reconstructed"][1] - 1)
                        < 1e-5,
                        "physical charge endpoint",
                    )
        differences = [b - a for a, b in zip(early, late)]
        photon.append(
            [n, slices, estimate(early, 4), estimate(late, 4), estimate(differences, 4)]
        )
        powers.append([n, *(estimate(values, 6) for values in zip(*slopes))])
    return {
        "SourceRows": table(
            [
                r"$N_4$",
                r"$\nu$ (four sites)",
                r"$\min H_W^2$",
                r"$N_{\rm eff}$",
                r"$f_0$",
                r"$\bar f_{\rm bulk}$",
            ],
            sites,
        ),
        "AgeRows": table(
            [r"$N_4$", "$T$", "4000 sweeps", "8000 sweeps", "Paired change"], photon
        ),
        "PowerRows": table([r"$N_4$", r"$\alpha_8$", r"$\alpha_{16}$"], powers),
    }


def paper_data():
    macros = probe_1005_tables()
    macros.update(probe_1011_tables())
    photons = [read(988, f"photon_{n}") for n in VOLUMES]
    flat = read(988, "calibration_0")["speed_squared"]
    check(flat == 3, "flat calibration")
    archive_rows, gaps = [], []
    for n, source in zip(VOLUMES, photons):
        check(n == source["N4"], "volume")
        archive_rows.append([n, source["seed"], source["snapshot"]])
        if n != 3072:
            gap = read(986, ("archive_" if n == 12288 else "") + f"gap_{n}")
            check(gap["sha256"] == source["source_sha256"], "gap geometry")
            gaps.append([n, decimal(gap["result"]["gap"], 5)])
    macros["GeometryRows"] = table(
        [r"$N_4$", "Chain seed", "Archived sweep"], archive_rows
    )
    macros["GapRows"] = table([r"$N_4$", r"$\min|\lambda(H_W)|$"], gaps)
    errors, normalized, plots = [], [], []
    for axis, style in [
        ("time", "teal,mark=*"),
        ("space", "orange!80!black,mark=triangle*"),
    ]:
        sets = []
        for source in photons + [read(988, "photon_0")]:
            r = source["result"]
            if axis == "space":
                r = r["spatial"]
            (small,) = [p for p in r["direct"] if p["eps"] == 1e-4]
            check(
                abs(small["longitudinal"] / small["scalar"] - 1) < 5.7e-14,
                "scalar partner",
            )
            errors.extend(
                abs(x - y)
                for x, y in zip(r["cup_speeds"], small["speeds"], strict=True)
            )
            sets.append([v / flat for v in r["cup_speeds"]])
        normalized.extend(v for row in sets[:-1] for v in row)
        plots.append(
            series(
                "only marks," + style,
                [(n, v) for n, row in zip(VOLUMES, sets) for v in row],
            )
        )
    macros["PhotonPlot"] = "\n".join(plots)
    macros["CupError"] = scientific(max(errors))
    macros["PhotonRange"] = f"{min(normalized):.3f}--{max(normalized):.3f}"
    spins = []
    for n in VOLUMES[:3]:
        source = read(988, f"spin_{n}")
        check(
            source["source_sha256"] == photons[VOLUMES.index(n)]["source_sha256"],
            "spin geometry",
        )
        for depth, b in source["result"]["bands"].items():
            spins.append(
                [
                    n,
                    depth,
                    decimal(min(b["ir"]["eigen"]), 4),
                    decimal(statistics.mean(b["ir"]["ipr"]), 6),
                    decimal(b["mean_shift_over_spacing"], 3),
                ]
            )
            check(min(b["pi_levels"]) > 0, "antiperiodic edge")
    macros["SpinRows"] = table(
        [
            r"$N_4$",
            "APE",
            r"$\lambda_{\min}$",
            r"$\langle {\rm IPR}\rangle_{\rm IR}$",
            r"$\delta_\pi/\Delta$",
        ],
        spins,
    )
    phases = read(988, "generation_1536")
    check(phases["source_sha256"] == photons[0]["source_sha256"], "loop geometry")
    rows = phases["result"]["rows"]
    macros["PhasePlot"] = "\n".join(
        series(style, [(r["eps"], r[key]) for r in rows if r["eps"]])
        for style, key in [
            ("teal,mark=*", "arg8"),
            ("orange!80!black,mark=square*", "arg16"),
        ]
    )
    (weak,) = [r for r in rows if r["eps"] == 0.125]
    macros["PhaseRatio"] = f"{weak['arg8'] / weak['arg16']:,.0f}"
    macros["PhaseEight"] = scientific(weak["arg8"])
    macros["PhaseFull"] = scientific(weak["arg16"])
    check(
        rows[0]["arg16"] > rows[0]["arg8"]
        and rows[-1]["arg16"] == rows[-1]["arg8"] == 0,
        "phase controls",
    )
    static, levels, flows, core = [], [], [], []
    for idx, (tag, n) in enumerate(
        [("curved", 3072), ("curved", 6048), ("flat", 3072)]
    ):
        label = f"{tag}_{n}"
        field = read(992, "field_" + label)
        s = read(992, "spectrum_" + label)
        c = read(992, "crossing_" + label)
        check(
            hashlib.sha256((json.dumps(field, indent=2) + "\n").encode()).hexdigest()
            == s["geometry"]["field_sha256"],
            "scan field",
        )
        parent = read(986, f"skyrmion_{n}")
        if tag == "curved":
            check(
                parent["sha256"]
                == field["mesh_sha256"]
                == photons[VOLUMES.index(n)]["source_sha256"],
                "slice parent",
            )
        run = parent["result"][tag]
        count = len(field["tet"])
        check(count == run["geometry"]["child_count"], "child count")
        if tag == "curved":
            for arm in run["arms"]:
                check(
                    arm["degree"] == 1
                    and arm["eps"] == 0
                    and arm["response"]["negative_modes"] == 0,
                    "static arm",
                )
                static.append(
                    [
                        count,
                        int(arm["c4"]),
                        decimal(arm["min_dot"], 4),
                        scientific(arm["gradient"]),
                        decimal(arm["response"]["horizontal_lambda_min"], 2),
                    ]
                )
        levels.append(
            [
                tag.capitalize(),
                count,
                decimal(c["root"], 4),
                decimal(c["vacuum_gap_at_root"], 4),
                decimal(c["next_abs"], 4),
                decimal(c["pearson"], 3),
                decimal(c["constant_minus_I_gap_at_3"], 3),
            ]
        )
        core.append((idx + 1, 100 * c["probability_on_top_charge_decile"]))
        sweep = s["rows"] if tag == "curved" else s["rows"][1:]
        for left, right in zip(sweep, sweep[1:]):
            dt = right["m"] - left["m"]
            if right["m"] <= 2:
                check(
                    min(map(abs, left["E"])) + min(map(abs, right["E"])) > dt,
                    "Weyl exclusion",
                )
            else:
                for endpoint in (left, right):
                    check(min(map(abs, endpoint["E"][1:])) > dt, "isolated candidate")
                check(left["E"][0] > 0 > right["E"][0], "flow direction")
        check(
            c["adjacent"][0]["E"] > 0 > c["adjacent"][-1]["E"]
            and min(x["overlap_squared"] for x in c["adjacent"]) > 0.99999
            and abs(c["anti_energy_sum"]) < 1e-14,
            "root tracking",
        )
        check(abs(sum(field["rho"]) - 1) < 1.1e-11, "signed volume")
        check(
            any(
                a["c4"] == field["c4"] and abs(a["energy"] - field["energy"]) < 1e-6
                for a in run["arms"]
            ),
            "relaxed arm energy",
        )
        style = [
            "teal,mark=*",
            "orange!80!black,mark=square*",
            "black!60,mark=triangle*",
        ][idx]
        flows.append(series(style, [(r["m"], r["E"][0]) for r in sweep if r["m"] > 0]))
    macros["StaticRows"] = table(
        [
            r"$N_3$",
            r"$c_4$",
            r"$\min q_i\!\cdot q_j$",
            r"$\|\nabla E\|$",
            r"$\lambda_{\rm hor}$",
        ],
        static,
    )
    macros["LevelRows"] = table(
        ["Slice", r"$N_3$", r"$m_* $", r"$g_I$", r"$|E_2|$", r"$r$", r"$g_{-I}(3)$"],
        levels,
    )
    macros["FlowPlot"] = "\n".join(flows)
    macros["CorePlot"] = series("ybar,mark=none,fill=teal!65,draw=teal", core)
    d = read(976, "probe_976_results")
    check(
        d["curved"][0]["snapshot"] == photons[0]["snapshot"]
        and d["curved"][0]["seed"] == photons[0]["seed"],
        "976 chain",
    )
    corrected = read(986, "physical_6048")["result"]["periodic"]["ir"]
    smeared = read(986, "smeared_physical_6048")["result"]["4"]["periodic"]
    ratio = statistics.median(smeared["uv"]["nipr"][-12:]) / statistics.median(
        smeared["ir"]["nipr"][:12]
    )
    check(
        decimal(min(corrected["values"]), 2) == "-33.49"
        and decimal(ratio, 1) == "20.3",
        "tensor band",
    )
    check(max(errors) < 1.23e-10, "cup bound")
    check(
        decimal(
            max(chain["gauge"]["left_right"]["error"] for chain in d["curved"]) * 1e14,
            2,
        )
        == "1.43",
        "symplectic orbit",
    )
    projected = read(986, "projected_qcd_1536")["result"]
    smooth = read(986, "smooth_qcd_1536")["result"]
    check(decimal(abs(smooth["orbit_imag"]) * 1e14, 2) == "6.56", "bounded color orbit")
    check(decimal(projected["total_phase"] * 1e15, 2) == "5.58", "paired color phases")
    macros["GWError"] = scientific(d["accuracy"]["gw"]["maximum"])
    return "".join(
        "\\newcommand{\\" + name + "}{%\n" + body + "%\n}\n"
        for name, body in macros.items()
    )


def replay(work):
    pin = "+leanprover/lean4:v4.36.0"
    env = dict(os.environ, LEAN_PATH=str(work))

    def run(command):
        p = subprocess.run(
            command,
            cwd=work,
            env=env,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        check(
            p.returncode == 0 and "warning:" not in p.stdout.lower(),
            f"{command}: {p.stdout}",
        )
        return p.stdout

    check("version 4.36.0" in run(["lean", pin, "--version"]), "Lean version")
    for module, digest in PINS.items():
        src = ROOT / "lean" / (module + ".lean")
        check(
            hashlib.sha256(src.read_bytes()).hexdigest() == digest,
            "certificate pin: " + module,
        )
        shutil.copy(src, work / src.name)
        run(["lean", pin, "-DwarningAsError=true", "-o", module + ".olean", src.name])
        run(["leanchecker", pin, "--fresh", module])
        source = src.read_text()
        (namespace,) = re.findall(r"^namespace (\w+)", source, re.M)
        names = re.findall(r"^theorem (\w+)", source, re.M)
        audit = work / "Dependencies.lean"
        audit.write_text(
            "import "
            + module
            + "\n"
            + "".join(f"#print axioms {namespace}.{n}\n" for n in names)
        )
        out = run(["lean", pin, "-DwarningAsError=true", audit.name])
        for n in names:
            (line,) = [s for s in out.splitlines() if f"'{namespace}.{n}'" in s]
            check(
                "does not depend on any axioms" in line
                or re.fullmatch(
                    r".*depends on axioms: \[(?:propext|Quot.sound|Classical.choice)(?:, (?:propext|Quot.sound|Classical.choice))*\]",
                    line,
                ),
                line,
            )
        print(
            f"{module}: fresh kernel replay, {len(names)} public theorem dependencies checked",
            flush=True,
        )


def check_pdf(work):
    """Compare page renderings so variable timestamps and PDF IDs are harmless."""
    for filename in ("main.tex", "references.bib", "paper_data.tex"):
        shutil.copy(HERE / filename, work / filename)
    proc = subprocess.run(
        ["latexmk", "-pdf", "-interaction=nonstopmode", "-halt-on-error", "main.tex"],
        cwd=work,
        capture_output=True,
        text=True,
    )
    check(proc.returncode == 0, proc.stdout + proc.stderr)
    for filename in ("main.log", "main.blg"):
        log = (work / filename).read_text()
        issues = [
            line
            for line in log.splitlines()
            if re.search(r"Warning|Overfull|Underfull|^!", line)
        ]
        check(not issues, str(issues))
    pages = []
    for label, pdf in [("archive", HERE / "main.pdf"), ("rebuild", work / "main.pdf")]:
        info = subprocess.check_output(["pdfinfo", pdf], text=True)
        pages.append(int(re.search(r"^Pages:\s+(\d+)$", info, re.M)[1]))
        subprocess.run(["pdftoppm", "-r", "96", "-png", pdf, work / label], check=True)
    check(pages[0] == pages[1], "PDF page counts differ")
    for i in range(1, pages[0] + 1):
        check(
            (work / f"archive-{i:02}.png").read_bytes()
            == (work / f"rebuild-{i:02}.png").read_bytes(),
            f"Rendered page {i} differs from the checked sources",
        )
    print(
        f"Clean TeX and BibTeX logs. All {pages[0]} rendered pages match the delivered PDF.",
        flush=True,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-data", action="store_true")
    args = parser.parse_args()
    content = paper_data()
    target = HERE / "paper_data.tex"
    if args.write_data:
        target.write_text(content)
    check(
        target.read_text() == content, "Manuscript numerical data differ from archive"
    )
    manuscript = (HERE / "main.tex").read_text()
    check(
        r"\input{paper_data}" in manuscript and "tabular" not in manuscript,
        "table sourcing",
    )
    for name in re.findall(r"\\newcommand\{\\(\w+(?:Rows|Plot))\}", content):
        check(manuscript.count("\\" + name) == 1, "table inclusion: " + name)
    print(
        "All table bodies and vector-plot coordinates match the raw measurements.",
        flush=True,
    )
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        check_pdf(Path(tmp))
        replay(Path(tmp))
