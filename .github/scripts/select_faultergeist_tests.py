import hashlib
import json
import os
import random
import sys


if __name__ == "__main__":
    event_name, seed, sample_size = sys.argv[1:4]
    # Test name, event count, sim time, sim limit, zephyr_config
    extra_args = {
        "hello_world": (15, '10us'),
        "cmark": (200, '10ms', 100000000),
        "dhry": (200, '10ms', 100000000),
        "zephyr_hello_world": (200, '10ms', 100000000, '-DCONFIG_VEER_EL2_TB_EXIT_ON_MAIN_RETURN=y'),
        "zephyr_philosophers": (200, '10ms', 100000000, '-DCONFIG_VEER_EL2_TB_EXIT_AFTER_MS=5000'),
    }
    full_tests = []
    for test_name in ['hello_world', 'cmark', 'dhry', 'zephyr_hello_world', 'zephyr_philosophers']:
        for fi_veer_idx in range(3):
            full_tests.append((test_name, fi_veer_idx, *extra_args[test_name]))
    rotation = os.environ.get("ROTATION")

    if event_name == "pull_request":
        pool = [test for test in full_tests]
        selected = sorted(random.Random(seed).sample(pool, min(int(sample_size), len(pool))), key=json.dumps)
    elif rotation:
        bucket, buckets = map(int, rotation.split("/"))
        dealt = sorted(full_tests, key=lambda test: hashlib.sha256(json.dumps(test, sort_keys=True).encode()).digest())
        selected = [test for test in full_tests if dealt.index(test) % buckets == bucket]
    else:
        selected = full_tests

    print(json.dumps(selected))
