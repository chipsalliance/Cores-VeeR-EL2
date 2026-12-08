# SPDX-License-Identifier: Apache-2.0

import hashlib
import json
import os
import random
import sys

# Usage: select_tests.py <event> <seed> <PR sample size> <tests> [<tests excluded from PR sampling>]
# Test lists are CSV or JSON arrays (items of any type).
# Pull requests run a random sample. Other events run the tests of the current rotation bucket if ROTATION
# ("<bucket>/<number of buckets>") is set, all tests otherwise. Tests sorted by the hash of their names are
# dealt to the buckets in turn, so each bucket gets an even share regardless of the order or the names.


def parse(tests):
    return json.loads(tests) if tests.startswith("[") else list(filter(None, tests.split(",")))


if __name__ == "__main__":
    event_name, seed, sample_size, full_tests = sys.argv[1:5]
    full_tests = parse(full_tests)
    exclude = parse(sys.argv[5]) if len(sys.argv) > 5 else []
    rotation = os.environ.get("ROTATION")

    if event_name == "pull_request":
        pool = [test for test in full_tests if test not in exclude]
        selected = sorted(random.Random(seed).sample(pool, min(int(sample_size), len(pool))), key=json.dumps)
    elif rotation:
        bucket, buckets = map(int, rotation.split("/"))
        dealt = sorted(full_tests, key=lambda test: hashlib.sha256(json.dumps(test, sort_keys=True).encode()).digest())
        selected = [test for test in full_tests if dealt.index(test) % buckets == bucket]
    else:
        selected = full_tests

    print(json.dumps(selected))
