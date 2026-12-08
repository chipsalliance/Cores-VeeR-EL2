# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Antmicro <www.antmicro.com>

import json
import random
import sys

if __name__ == "__main__":
    event_name, seed, pr_sample_size, div, first, last = sys.argv[1:7]

    full_tests = [i for i in range(int(first), int(last))]
    pr_sample_size = int(pr_sample_size)
    div = int(div)
    first = int(first)
    last = int(last)

    if event_name == "pull_request":
        selected = sorted(random.Random(seed).sample(full_tests, min(pr_sample_size, len(full_tests))))
        selected = [(s, s) for s in selected]
    else:
        length = (last - first + 1)
        step = length//div
        larger = length - step*div
        selected = []
        for i in range(div):
            if i < larger:
                selected.append((first + i*(step+1), first + (i+1)*(step+1)))
            else:
                selected.append((first + i*step + larger, first + (i+1)*step + larger - 1))

    print(json.dumps(selected))
