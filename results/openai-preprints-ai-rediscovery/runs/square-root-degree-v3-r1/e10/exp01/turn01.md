```python
import hashlib, json, math, tempfile, time, warnings
from collections import Counter
from fractions import Fraction
from pathlib import Path
import numpy as np
from scipy.optimize import linprog, OptimizeWarning

warnings.filterwarnings("ignore", category=OptimizeWarning)
out = Path(tempfile.mkdtemp(prefix="seven-walsh-chambers-"))
start = time.monotonic()
n = 7
N = 1 << n
U = (1 << N) - 1
# If c_0 <= ... <= c_6 and d_i = c_i - c_{i-1}, cost(s) = tails[s] dot d.
tails = np.array([[(s >> i).bit_count() for i in range(n)] for s in range(N)], dtype=int)
down = [sum(1 << t for t in range(N) if np.all(tails[t] <= tails[s])) for s in range(N)]
up = [sum(1 << t for t in range(N) if down[t] >> s & 1) for s in range(N)]
strictdown = [down[s] ^ (1 << s) for s in range(N)]

def antichains(pool, K=0, maxima=()):
    yield K, maxima
    while pool:
        bit = pool & -pool
        s = bit.bit_length() - 1
        pool ^= bit
        yield from antichains(pool & ~up[s], K | down[s], maxima + (s,))

def integerize(xs):
    fs = [Fraction(float(x)).limit_denominator(100000) for x in xs]
    den = math.lcm(*(x.denominator for x in fs))
    v = [x.numerator * (den // x.denominator) for x in fs]
    g = math.gcd(*v)
    assert g > 0 and min(v) >= 0
    return [x // g for x in v]

counts, covered = Counter(), Counter()
yes = (out / "chambers.jsonl").open("w")
no = (out / "nonchambers.jsonl").open("w")
digest = hashlib.sha256()
for K, maxs in antichains(U):
    if not K:  # the empty mask always has cost zero
        continue
    mins = [t for t in range(N) if not (K >> t & 1) and not (strictdown[t] & ~K)]
    if not mins:
        d = [1] * n
    else:
        # Row (t,s) requires cost(t) > cost(s), with t minimal out and s maximal in.
        H = (tails[mins, None, :] - tails[np.array(maxs)[None, :], :]).reshape(-1, n)
        k = len(H)
        sol = linprog([0]*n + [-1], A_ub=np.column_stack((-H, np.ones(k))),
                      b_ub=np.zeros(k), A_eq=[[1]*n + [0]], b_eq=[1],
                      bounds=[(0,None)]*n + [(None,None)], method="highs-ds",
                      options={"threads": 1})
        assert sol.success
        if sol.x[-1] > 1e-8:
            d = integerize(sol.x[:n])
        else:
            y = integerize(-sol.ineqlin.marginals)
            # Exact obstruction: a nonzero nonnegative integer sum of the
            # required strictly positive rows has all coordinates nonpositive.
            assert all(sum(a * int(b) for a,b in zip(y,col)) <= 0 for col in H.T)
            no.write(json.dumps([hex(K), [(i,a) for i,a in enumerate(y) if a]])+"\n")
            counts["infeasible"] += 1
            continue
    c = list(np.cumsum(d).astype(int).tolist())
    T = max(sum(c[i] for i in range(n) if s >> i & 1) for s in maxs)
    # c/(T+1/2) realizes K even when T=0.
    rebuilt = sum(1 << s for s in range(N) if sum(c[i] for i in range(n) if s >> i & 1) <= T)
    assert K == rebuilt
    yes.write(json.dumps([hex(K), c, T, maxs, mins])+"\n")
    digest.update(K.to_bytes(16,"little"))
    active = sum((K >> (1 << i)) & 1 for i in range(n))
    covered[active, max(s.bit_count() for s in maxs)] += 1
    counts["realized"] += 1

yes.close()
no.close()
print("artifact directory:",out)
print("classification:",dict(counts),"seconds:",round(time.monotonic()-start,1))
print("ordered-chamber digest:",digest.hexdigest())
print("rows: allowed singletons; columns: maximum allowed cardinality 0..7")
for a in range(8):
    print(a,[covered[a,j] for j in range(8)])
```
