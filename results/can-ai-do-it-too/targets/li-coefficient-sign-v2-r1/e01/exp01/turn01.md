```python
from collections import Counter
import hashlib
import json
from tempfile import NamedTemporaryFile

def partitions(n, cap):
    if n == 0:
        yield ()
        return
    for k in range(min(n, cap), 0, -1):
        for tail in partitions(n - k, k):
            yield (k,) + tail

def packing(arms, p):
    # p[0] is the hub block. Return an arm index for each remaining part.
    free = list(arms)
    assignment = []
    failed = set()

    def place(i):
        if i == len(p):
            return True
        key = (i, tuple(sorted(free)))
        if key in failed:
            return False
        tried = set()
        for j in (3, 2, 1, 0):
            f = free[j]
            if f < p[i] or f in tried:
                continue
            tried.add(f)
            free[j] -= p[i]
            assignment.append(j)
            if place(i + 1):
                return True
            assignment.pop()
            free[j] += p[i]
        failed.add(key)
        return False

    return tuple(assignment) if place(1) else None

def save_certificate(n, arms, groups):
    digest = hashlib.sha256()
    count = 0
    with NamedTemporaryFile(mode="wb", prefix="spider_%d_%d_%d_%d_" %
                           (n, *arms[:3]), suffix=".jsonl", dir=".",
                           delete=False) as out:
        for group in groups:
            for p in group:
                w = packing(arms, p)
                assert w is not None and len(w) == len(p) - 1
                # Record blocks in tip-to-hub order on each arm.
                blocks = [[], [], [], []]
                for size, j in zip(p[1:], w, strict=True):
                    blocks[j].append(size)
                slack = [cap - sum(b) for cap, b in zip(arms, blocks)]
                assert min(slack) >= 0 and 1 + sum(slack) == p[0]
                line = (json.dumps([p, blocks], separators=(",", ":")) + "\n").encode()
                out.write(line)
                digest.update(line)
                count += 1
    print("CPET", n, arms, "verified types", count, "file", out.name,
          "sha256", digest.hexdigest(), flush=True)

print("n | spiders | pass uniform | pass <=2 distinct | CPET | distinct rejection witnesses",
      flush=True)
total = [0] * 4
for n in range(22, 44):
    groups = [[], [], []]
    for p in partitions(n, n):
        groups[min(len(set(p)), 3) - 1].append(p)
    for group in groups:
        group.sort(key=lambda p: (p[-1] == 1, p[0] - p[-1], len(p), p))

    counts = [0] * 4
    misses = Counter()
    late = []
    for c in range(2, (n - 2) // 3 + 1):
        for b in range(c, (n - 2 - c) // 2 + 1):
            a = n - 2 - b - c
            arms = (a, b, c, 1)
            assert a >= b >= c and 1 + sum(arms) == n
            counts[0] += 1
            for stage, group in enumerate(groups, 1):
                missing = next((p for p in group if packing(arms, p) is None), None)
                if missing is not None:
                    misses[missing] += 1
                    if stage == 3:
                        late.append((arms, missing))
                    break
                counts[stage] += 1
            else:
                save_certificate(n, arms, groups)

    assert sum(misses.values()) + counts[3] == counts[0]
    print(n, *counts, len(misses), sep=" | ", flush=True)
    if late:
        print("passed two-size sieve but missing:", late[:5], flush=True)
    total = [x + y for x, y in zip(total, counts)]
print("TOTAL", *total, flush=True)
```
