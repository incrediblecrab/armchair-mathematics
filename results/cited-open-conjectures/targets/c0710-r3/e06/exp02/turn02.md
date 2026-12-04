```python
import math, pathlib, re, subprocess, time

exe = pathlib.Path("/tmp/short_triple_rabbh7vc/sieve")
deadline = time.monotonic() + 285

def run(lo, hi, J, target):
    text = subprocess.check_output(
        [str(exe), str(lo), str(hi), str(J), str(target)],
        text=True, timeout=max(1, deadline-time.monotonic()))
    print(text, end="", flush=True)
    m = re.search(r"seeds=(\d+) modular_survivors=(\d+) qualifying_seeds=(\d+)", text)
    return tuple(map(int, m.groups()))

# Independent audit without residue masks, including windows starting before the seed.
V = 36
seeds = qualifying = 0
for v in range(2, V+1):
    for u in range(1, v):
        if math.gcd(u,v) != 1:
            continue
        for j in range(2, 17):
            for i in range(1, j):
                D, X = j*u-i*v, i*v*v-j*u*u
                if min(D,X) <= 0:
                    continue
                seeds += 1
                A, q = X*X, 4*D*u*v*(v-u)
                hits = []
                for k in range(j-56, 57):
                    n = A+k*q
                    if n >= 0 and math.isqrt(n)**2 == n:
                        hits.append(k)
                assert {0,i,j}.issubset(hits)
                qualifying += any(max(j,hits[t+11])-min(0,hits[t]) <= 56
                                  for t in range(len(hits)-11))
a, _, b = run(2,V,16,12)
assert (a,b) == (seeds,qualifying) and b > 0
print("independent exact 12-hit audit:", seeds, "seeds,", qualifying, "qualify", flush=True)

last = 4096
total, survivors, winners = 109250997, 0, 0
for hi in (8192, 16384, 24576, 32768):
    try:
        n, s, w = run(last+1, hi, 16, 13)
    except subprocess.TimeoutExpired:
        print("unfinished interval omitted", flush=True)
        break
    total += n
    survivors += s
    winners += w
    last = hi
    print("completed V =", last, "cumulative seeds =", total,
          "modular survivors =", survivors, "13-hit seeds =", winners,
          "coverage floor(16 V^2/56) =", 16*last*last//56, flush=True)
    if winners:
        break
```
