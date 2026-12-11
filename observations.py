"""Read the structured observations in the public evidence table."""
import csv
import json
from functools import lru_cache
from pathlib import Path

@lru_cache
def _records():
    csv.field_size_limit(64 * 1024 * 1024)
    rows = {}
    with Path(__file__).with_name("observations.tsv").open(newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            index = (int(row["probe"]), row["record"])
            value = json.loads(row["value"])
            if row["field"]:
                rows.setdefault(index, {})[row["field"]] = value
            else:
                rows[index] = value
    return rows

def read(probe, name):
    return _records()[probe, name]
