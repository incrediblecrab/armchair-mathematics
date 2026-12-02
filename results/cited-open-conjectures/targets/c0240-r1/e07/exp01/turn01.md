```python
from pathlib import Path
from tempfile import mkdtemp
import shutil
import sys

work = Path(mkdtemp(prefix="eight_hosts_", dir=".")).resolve()
source = r'''
from fractions import Fraction as F
from itertools import combinations_with_replacement, count
from collections import Counter, defaultdict
from functools import lru_cache
from math import gcd, lcm
from random import Random

def parts(total, length, cap):
    if length == 0:
        if total == 0:
            yield ()
        return
    for a in range(min(cap, total-length+1), 0, -1):
        for rest in parts(total-a, length-1, a):
            yield (a,) + rest

def templates():
    # m=0: unrestricted h; otherwise h has order m and is normalized to 1/m.
    for m in [0, *range(2, 8)]:
        for f in ([0] if not m else range(1, 8//m+1)):
            for p in (1, 2, 3):
                for runs in parts(8-m*f, p, m-1 if m else 8):
                    yield m, f, runs

def forms(T):
    m, f, runs = T
    lengths = (m,)*f + runs
    dim = len(lengths)-1 + (not m)
    ds, starts, ends = [], [], []
    for i, size in enumerate(lengths):
        def point(j):
            a = [0]*dim
            if i:
                a[i-1] = 1
            if not m:
                a[-1] = j
            return (F(j,m) if m else F(0), *a)
        ds.extend(point(j) for j in range(size))
        if i >= f:
            starts.append(point(-1))
            ends.append(point(size))
    return ds, starts+ends

def one_dim_roots(ds, degree):
    sums = {(sum(ds[i][0] for i in I) % 1, sum(ds[i][1] for i in I))
            for I in combinations_with_replacement(range(8), degree)}
    roots = set()
    for c,a in sums:
        for e,b in sums:
            if a > b:
                roots.update(((e-c+j)/(a-b)) % 1 for j in range(a-b))
    return roots

def generic(excluded):
    for q in count(1):
        for j in range(q):
            t = F(j,q)
            if t not in excluded:
                return t

def instantiate(ds, forbidden, t):
    D = {(c+a*t) % 1 for c,a in ds}
    if len(D) != 8 or any((c+a*t) % 1 in D for c,a in forbidden):
        return None
    n = lcm(*(x.denominator for x in D))
    return n, tuple(sorted(int(n*x) for x in D))

@lru_cache(None)
def canonical(n, D):
    return n, min(tuple(sorted((u*(x-a)) % n for x in D))
                  for u in range(1,n) if gcd(u,n)==1 for a in D)

def submasks(x):
    y = x
    while True:
        yield y
        if not y:
            return
        y = (y-1)&x

@lru_cache(None)
def poolscan(n, D):
    hosts = sorted({sum(1 << ((x+s) % n) for x in D) for s in range(n)})
    incidence = defaultdict(int)
    for i,H in enumerate(hosts):
        for y in submasks(H):
            incidence[y] |= 1 << i
    Dmask = sum(1 << x for x in D)
    eligible = [(y,y.bit_count(),w,w.bit_count()) for y,w in incidence.items()
                if w.bit_count() >= 3]
    best, survivors = 0, []
    for X,k,w,r in eligible:
        if X & ~Dmask or k < 3:
            continue
        size = sum(bool(v&w) for y,j,v,s in eligible if j<k or (j==k and s>=r))
        best = max(best,size)
        if size > 256:
            survivors.append((X,size))
    return best, tuple(survivors)

@lru_cache(None)
def basis(n,D):
    hosts = sorted({tuple(sorted((x+s)%n for x in D)) for s in range(n)})
    inc = [[i for i,H in enumerate(hosts) if x in H] for x in range(n)]
    rng = Random(731*n+sum(1<<x for x in D))
    for trial in range(150):
        order = list(range(n))
        rng.shuffle(order)
        span = [{0} for H in hosts]
        col = [0]*n
        for x in order:
            banned = set().union(*(span[i] for i in inc[x]))
            choices = sorted(set(range(1,256))-banned)
            if not choices:
                break
            c = col[x] = rng.choice(choices)
            for i in inc[x]:
                span[i].update([z^c for z in span[i]])
        else:
            for H in hosts:
                s = {0}
                for x in H:
                    s |= {z^col[x] for z in s}
                assert len(s)==256
            return tuple(col)
    return ()
'''
(work / "eight.py").write_text(source)
sys.path.insert(0, str(work))
from eight import *

print("WORK", work, "CXX", shutil.which("c++"), flush=True)
Ts = list(templates())
print("template_counts_by_free_dimension",
      sorted(Counter(len(forms(T)[0][0])-1 for T in Ts).items()))
models = set()
for T in Ts:
    ds, forbidden = forms(T)
    if len(ds[0]) != 2:
        continue
    P, Q = one_dim_roots(ds,2), one_dim_roots(ds,3)
    assert P <= Q
    stats = Counter()
    best = 0
    for t in [*sorted(P), None]:
        # None denotes all points avoiding the finite exceptional set.
        rep = generic(Q) if t is None else t
        obj = instantiate(ds,forbidden,rep)
        if obj is None:
            stats["invalid_pair"] += 1
            continue
        stats["valid_pair"] += 1
        size, anchors = poolscan(*canonical(*obj))
        best = max(best,size)
        if anchors:
            stats["surviving_pair"] += 1
            for v in ([t] if t is not None else [*sorted(Q-P),rep]):
                actual = instantiate(ds,forbidden,v)
                assert actual is not None
                key = canonical(*actual)
                assert poolscan(*key)[0] == size
                models.add(key)
                stats["surviving_triple_visits"] += 1
    print("template",T, "pair_strata",len(P)+1, dict(stats), "max_pool",best)
for n,D in sorted(models):
    size,A = poolscan(n,D)
    col = basis(n,D)
    print("model",n,D,"max_pool",size,"surviving_anchors",len(A),
          "verified_256_color_certificate" if col else "clique_test_pending",col)
```
