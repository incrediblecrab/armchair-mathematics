```python
from functools import cache
from itertools import accumulate
from collections import Counter
from ctypes.util import find_library
from importlib.util import find_spec
from pathlib import Path
import tempfile, json, random

def lr(triple, cap):
    lam, mu, nu = triple
    n = len(nu)
    if len(lam) > n or len(mu) > n or sum(lam) + sum(mu) != sum(nu):
        return 0
    lam = tuple(lam) + (0,) * (n - len(lam))
    mu = tuple(mu)
    q = len(mu)
    if any(a > b for a, b in zip(lam, nu)):
        return 0
    if not q:
        return int(lam == tuple(nu))

    @cache
    def rows(i, used, above):
        if i == n:
            return int(used == mu)
        width = nu[i] - lam[i]
        lo, hi, prefixlo, prefixhi = [], [], [], []
        for j in range(q):
            # Future rows interlace the content prefixes; future letters
            # add horizontal strips to the intermediate outer shape.
            k = j + n - i - 1
            lo.append(max(0, mu[k] - used[j]) if k < q else 0)
            hi.append(min(mu[j] - used[j],
                          used[j-1] - used[j] if j else width))
            k = i + q - j - 1
            prefixlo.append(max(0, nu[k] - lam[i]) if k < n else 0)
            bound = (above[j-1] if j else lam[i-1]) if i else nu[i]
            prefixhi.append(min(width, bound - lam[i]))
        if any(a > b for a, b in zip(lo, hi)):
            return 0
        sl = list(accumulate(lo[::-1]))[::-1] + [0]
        sh = list(accumulate(hi[::-1]))[::-1] + [0]
        row = [0] * q

        def fill(j, s):
            if j == q:
                return rows(i + 1, tuple(a+b for a, b in zip(used, row)),
                            tuple(lam[i]+x for x in accumulate(row)))
            low = max(lo[j], prefixlo[j]-s, width-s-sh[j+1])
            high = min(hi[j], prefixhi[j]-s, width-s-sl[j+1])
            ans = 0
            for x in range(low, high+1):
                row[j] = x
                ans += fill(j+1, s+x)
                if ans >= cap:
                    return cap
            return ans
        return fill(0, 0)
    ans = rows(0, (0,)*q, ())
    rows.cache_clear()
    return ans

@cache
def parts(s, n, top):
    if s == 0:
        return ((),)
    if not n:
        return ()
    return tuple((x,)+p for x in range(1, min(s,top)+1)
                 for p in parts(s-x, n-1, x))

def plus(b, u, t):
    def side(p, v):
        return tuple((p[i] if i<len(p) else 0) +
                     t*(v[i] if i<len(v) else 0)
                     for i in range(max(len(p),len(v))))
    return tuple(side(p,v) for p,v in zip(b,u))

def repeat(b, m):
    return tuple(tuple(a for a in p for _ in range(m)) for p in b)

seeds, dirs = [], []
for s in range(2, 15):
    for nu in parts(s,5,s):
        seed_ok = len(nu) == 5 and s >= 9
        dir_ok = s <= 10 and nu[0] >= 2
        if not (seed_ok or dir_ok):
            continue
        for a in range(1, s//2+1):
            for l in parts(a,4,a):
                for m in parts(s-a,4,s-a):
                    if a == s-a and l > m:
                        continue
                    if any(len(p)>len(nu) or any(x>y for x,y in zip(p,nu))
                           for p in (l,m)):
                        continue
                    h = (l,m,nu)
                    c = lr(h,4)
                    if seed_ok and c == 3:
                        seeds.append(h)
                    if dir_ok and c == 1:
                        dirs.append(h)
print("pool sizes:", len(seeds), len(dirs), flush=True)

rng = random.Random(261021921)
S = rng.sample(sorted(seeds), min(24,len(seeds)))
U = []
for growth in sorted({u[2][0] for u in dirs}, reverse=True):
    group = sorted(u for u in dirs if u[2][0] == growth)
    U.extend(rng.sample(group,min(5,len(group))))
base2 = [lr(repeat(b,2),7) for b in S]
assert all(x >= 5 for x in base2)
stats, pilot, suspects = Counter(), [], []
for i,b in enumerate(S):
    for j,u in enumerate(U):
        A, B = None, 0 if base2[i] == 7 else None
        for t in (1,2):
            h = plus(b,u,t)
            if A is None and lr(h,4) == 4:
                A = t
            if B is None and lr(repeat(h,2),7) == 7:
                B = t
            if B is not None and (A is None or B < A):
                suspects.append((i,j,B))
                break
            if A is not None and B is not None:
                break
        stats[A,B] += 1
        pilot.append((i,j,A,B))

work = Path(tempfile.mkdtemp(prefix="ktt-ray-"))
(work/"pilot.json").write_text(json.dumps(dict(S=S,U=U,base2=base2,pilot=pilot)))
print("sample:",len(S),len(U),"seed doubled histogram:",dict(Counter(base2)))
print("thresholds (None means >2, NOT infinity):",
      sorted(stats.items(), key=str))
print("possible witnesses:", [(S[i],U[j],t) for i,j,t in suspects[:5]])
print("private experiment directory:",work)
print("exact solver availability:",
      {k:find_library(k) for k in ("isl","z3","gmp","ppl")},
      {k:bool(find_spec(k)) for k in ("islpy","z3","lrcalc")})
```
