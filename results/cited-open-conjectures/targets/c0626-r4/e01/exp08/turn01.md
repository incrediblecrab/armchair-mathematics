```python
from itertools import combinations, permutations, product
from collections import Counter
import numpy as np

E = list(combinations(range(6), 2))
I = np.array([[int(v in e) for e in E] for v in range(6)], dtype=np.int64)
P = np.array([[E.index(tuple(sorted((p[i], p[j])))) for i,j in E]
              for p in permutations(range(6))])
# An orbit key for deficits in [0,4], with 15 base-8 digits.
weights = 8**np.arange(15, dtype=np.int64)
orbit_weights = weights[P]
def canon(d):
    return int(np.min(orbit_weights @ d))

def deficit_reps():
    reps = {0: np.zeros(15, dtype=np.int64)}
    for depth in range(10):
        nxt = {}
        for d in reps.values():
            for e in np.flatnonzero(d < 4):
                t = d.copy()
                t[e] += 1
                key = canon(t)
                if key not in nxt:
                    nxt[key] = t
        reps = nxt
    return reps.values()

cuts = np.array(list(product(range(3), repeat=6)), dtype=np.int64)
A, B, R = (cuts == 1), (cuts == 2), (cuts == 0)
sgn = A.astype(np.int64) - B
outside = R.sum(axis=1)
cost = np.stack([B[:,i].astype(np.int64)*(~A[:,j]) +
                 B[:,j].astype(np.int64)*(~A[:,i]) for i,j in E], axis=1)
def has_factor(m, q, d, base):
    lhs = base + q*(sgn @ d)
    for u in np.flatnonzero(lhs < outside):
        if lhs[u] < 0:
            return False
        remaining = set(map(int, np.flatnonzero(R[u])))
        h = 0
        while remaining:
            v = remaining.pop()
            comp = [v]
            for w in comp:
                for z in tuple(remaining):
                    if m[E.index(tuple(sorted((w,z))))]:
                        remaining.remove(z)
                        comp.append(z)
            crossing = sum(int(m[e]) for e,(i,j) in enumerate(E)
                           if (i in comp and B[u,j]) or (j in comp and B[u,i]))
            h += (q*int(d[comp].sum()) + crossing) % 2
        if lhs[u] < h:
            return False
    return True

profiles = {k:np.array([d for d in product(range(5), repeat=6) if sum(d)==2*k])
            for k in (5,6)}
def test(m, q, k):
    deg = I @ m
    ds = profiles[k]
    ds = ds[(q*ds <= deg).all(axis=1)]
    # Nearest to taking the same proportion of every edge; integer scores only.
    score = ((int(m.sum())*ds - k*deg)**2).sum(axis=1)
    base = cost @ m
    for rank,j in enumerate(np.argsort(score,kind="stable"), 1):
        if has_factor(m,q,ds[j],base):
            return rank, tuple(sorted(map(int,ds[j])))
    return 0, ()

def extreme_reps(q,k):
    total = (k+5)*q-5
    full, rem = divmod(total,q-1)
    seen = set()
    for c in combinations(range(15),full):
        s = set(c)
        for t in (set(range(15))-s if rem else [-1]):
            code = 15*sum(1<<j for j in c) + max(0,t)
            if code in seen:
                continue
            keys = 15*(np.left_shift(1,P[:,c]).sum(axis=1)) + (P[:,t] if rem else 0)
            seen.update(map(int,keys))
            m = np.zeros(15,dtype=np.int64)
            m[list(c)] = q-1
            if rem: m[t] = rem
            yield m

def run(name, seq, q, k, orbit_count=False):
    ranks, shapes = Counter(), Counter()
    labelled = 0
    regular = 0
    for m in seq:
        assert int(m.sum()) == (k+5)*q-5 and min(m)>=0 and max(m)<q
        r,s = test(m,q,k)
        ranks[r] += 1
        shapes[s] += 1
        if orbit_count:
            labelled += 720//int(np.all(m[P]==m,axis=1).sum())
            regular += int(has_factor(m,q,np.array([2]*6),cost@m))
        if not r:
            print("CANDIDATE",q,k,m.tolist(),flush=True)
            return
    print(name,q,k,"tested",sum(ranks.values()),"first choice succeeds",ranks[1],
          "max tries",max(ranks),"selected profiles",dict(shapes),
          ("labelled",labelled,"regular",regular) if orbit_count else "",flush=True)

run("exhaustive", (4-d for d in deficit_reps()), 5,6,True)
rng = np.random.default_rng(62351)
def random_matrices(q,k,n):
    L=(k+5)*q-5
    for t in range(n):
        if t%2:
            m=np.zeros(15,dtype=np.int64)
            order=rng.permutation(15)
            for i,e in enumerate(order):
                lo=max(0,L-int(m.sum())-(14-i)*(q-1))
                hi=min(q-1,L-int(m.sum()))
                m[e]=rng.integers(lo,hi+1)
        else:
            m=rng.multivariate_hypergeometric(np.full(15,q-1),L)
        yield m
for q,k in [(9,5),(25,6),(27,5),(125,6),(81,5)]:
    run("extreme orbits",extreme_reps(q,k),q,k)
    run("random",random_matrices(q,k,400),q,k)
```
