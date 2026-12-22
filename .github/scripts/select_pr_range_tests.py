# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Antmicro <www.antmicro.com>

import json
import os
import random
import sys

if __name__ == "__main__":
    event_name, seed, pr_sample_size, div, first, last = sys.argv[1:7]

    full_tests = [i for i in range(int(first), int(last))]
    pr_sample_size = int(pr_sample_size)
    div = int(div)
    first = int(first)
    last = int(last)
    rotation = os.environ.get("ROTATION")
    bucket = 0
    buckets = 1
    if rotation:
        bucket, buckets = map(int, rotation.split("/"))

    if event_name == "pull_request":
        selected = sorted(random.Random(seed).sample(full_tests, min(pr_sample_size, len(full_tests))))
        selected = [(s, s) for s in selected]
    else:
        total_length = (last - first + 1)
        bucket_step = total_length // buckets
        bucket_larger = total_length - bucket_step*buckets
        bucket_first = first + bucket_step*bucket + (
            bucket_larger if bucket > bucket_larger else bucket
        )
        bucket_last = first + bucket_step*(bucket+1) + (
            bucket_larger if bucket > bucket_larger else bucket
        )
        length = (bucket_last - bucket_first + 1)
        step = length//div
        larger = length - step*div
        selected = []
        for i in range(div):
            if i < larger:
                selected.append((bucket_first + i*step + i, first + (i+1)*step + i))
            else:
                selected.append((bucket_first + i*step + larger, first + (i+1)*step + larger - 1))

    print(json.dumps(selected))
