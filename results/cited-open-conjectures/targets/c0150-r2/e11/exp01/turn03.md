```python
from pathlib import Path
from math import prod
import shutil
import subprocess
import time

work = Path("ps29-g799tvdu").resolve()
exe = work / "sieve"
assert exe.is_file()
N, p = 5_469_566_585, 998_244_353
start = time.monotonic()

# Independent sample check: ps_k is a polynomial of degree <=29 in X=q^k,
# since each power sum of degree j specializes to (1-X^j)/(1-q^j).
# Interpolate at X=0 using actual finite proper-coloring sums for k=0,...,29.
def interpolation_weights(q):
    xs = [pow(q, k, p) for k in range(30)]
    assert len(set(xs)) == 30
    return [prod(-y for y in xs if y != x) *
            pow(prod(x-y for y in xs if y != x) % p, -1, p) % p for x in xs]

weights = {q: interpolation_weights(q) for q in (3, 9)}

def check_sample(tree_id, a, b):
    bits = f"{tree_id:b}"
    assert len(bits) == 58
    stack, children, sizes = [], [], []
    for i, bit in enumerate(bits):
        if bit == "1":
            stack.append([])
        else:
            ch = stack.pop()
            v = len(children)
            children.append(ch)
            sizes.append(1 + sum(sizes[u] for u in ch))
            if stack:
                stack[-1].append(v)
            else:
                assert i == 57
    assert not stack and sizes[-1] == 29 and max(sizes[u] for u in children[-1]) <= 14
    for q, expected in ((3, a), (9, b)):
        colors = [pow(q, i, p) for i in range(29)]
        stable = 0
        for k in range(1, 30):
            dp = []
            for ch in children:
                row = colors[:k]
                for u in ch:
                    sub = dp[u]
                    total = sum(sub) % p
                    row = [x*(total-y) % p for x, y in zip(row, sub)]
                dp.append(row)
            stable += weights[q][k] * sum(dp[-1])
        assert stable % p == expected, (tree_id, q, stable % p, expected)

def byte_count(directory):
    return sum(f.stat().st_size for f in directory.iterdir())

lo = 100_000_000
assert byte_count(work / f"p0-{lo}") == 4*lo
chunk = 400_000_000
while lo < N:
    hi = min(N, lo + chunk)
    dst = work / f"p{lo}-{hi}"
    if not dst.exists():
        remaining = 265 - (time.monotonic() - start)
        if remaining < 35:
            break
        assert shutil.disk_usage(work).free >= 4*(hi-lo) + 12*2**30
        tmp = work / f"building-{lo}-{hi}"
        tmp.mkdir()
        t = time.monotonic()
        run = subprocess.run([str(exe), str(lo), str(hi), str(tmp), "prefix"],
                             cwd=work, capture_output=True, text=True, timeout=remaining)
        if run.returncode:
            raise RuntimeError((run.returncode, run.stdout, run.stderr))
        samples = []
        for line in run.stdout.splitlines():
            if line.startswith("sample "):
                idx, tree, a, b = map(int, line.split()[1:])
                check_sample(tree, a, b)
                samples.append(idx)
        assert samples == [lo, hi-1]
        assert f"completed prefix {lo} {hi} visited {hi-lo} wrote {hi-lo}" in run.stdout
        assert byte_count(tmp) == 4*(hi-lo)
        tmp.rename(dst)
        print("verified interval", lo, hi, "seconds", round(time.monotonic()-t, 2),
              flush=True)
    else:
        assert byte_count(dst) == 4*(hi-lo)
    lo = hi

print("contiguous recoverable prefix records:", lo, "of", N,
      "bytes:", 4*lo, "seconds:", round(time.monotonic()-start, 2),
      "free GiB:", round(shutil.disk_usage(work).free/2**30, 1), flush=True)
```
