```python
import tempfile, pathlib, runpy, time, random
root = pathlib.Path(tempfile.mkdtemp(prefix="packing31_"))
src = r'''
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import gzip, json
from pathlib import Path

N = 31
G = (1 << N) - 1
def rot(m, t):
    t %= N
    return ((m << t) & G) | (m >> (N-t))
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b
def mask(it):
    return sum(1 << x for x in it)

def orbits(D, cap=850000):
    # Count H subset D, i.e. masks having witness 0. Intersections only shrink.
    F = {G: 1}
    R = mask((-i) % N for i in bits(D))
    for x in bits(D):
        W = rot(R, x)
        E = F.copy()
        for m, w in F.items():
            q = m & W
            if q.bit_count() >= 4:
                E[q] = E.get(q, 0) + w
        F = E
        if len(F) > cap:
            raise OverflowError(("anchored states", len(F), "at coordinate", x))
    incidence = sum(F.values())
    out = {}
    while F:
        m, w = F.popitem()
        if m == G:
            assert w == 1
            out[G] = w
            continue
        aligned = [rot(m, -i) for i in bits(m)]
        assert len(set(aligned)) == m.bit_count()
        for q in aligned:
            if q != m:
                assert F.pop(q) == w
        out[min(aligned)] = w
    assert sum((1 if m == G else m.bit_count())*w for m,w in out.items()) == incidence
    return out

@lru_cache(maxsize=65536)
def pack_shifts(forbidden):
    # Self-orbit pricing: solve the disjoint-rotation packing exactly, fixing shift 0.
    allowed = G ^ forbidden
    adj = [rot(allowed,i) for i in range(N)]
    def find(c, k):
        if not k:
            return 0
        while c.bit_count() >= k:
            b = c & -c
            c ^= b
            a = find(c & adj[b.bit_length()-1], k-1)
            if a is not None:
                return a | b
        return None
    for extra in range(min(6,allowed.bit_count()),-1,-1):
        a = find(allowed, extra)
        if a is not None:
            return a | 1
    raise AssertionError

def by_size_lower(hist):
    import numpy as np
    from scipy.optimize import linprog
    sizes = sorted(hist)
    pats = []
    def rec(j, space, counts):
        if j == len(sizes):
            pats.append(counts)
            return
        k = sizes[j]
        for i in range(space//k + 1):
            rec(j+1, space-i*k, counts+(i,))
    rec(0,N,())
    A = np.array(pats, dtype=float)
    b = np.array([hist[k] for k in sizes],dtype=float)
    lp = linprog(-b/max(b), A_ub=A, b_ub=np.ones(len(pats)), bounds=(0,None),method="highs")
    assert lp.success
    v = [max(Fraction(),Fraction(float(x)).limit_denominator(10000)) for x in lp.x]
    den = max(sum(i*q for i,q in zip(p,v)) for p in pats)
    v = [q/den for q in v]
    return sum(hist[k]*q for k,q in zip(sizes,v)), [(k,str(q)) for k,q in zip(sizes,v) if q]

def test(D, root):
    d = D.bit_count()
    target = 1 << d
    O = orbits(D)
    hist = Counter()
    for m,w in O.items():
        hist[m.bit_count()] += (1 if m == G else N)*w
    raw = sum(hist.values())
    if raw <= target:
        return (d, D, len(O), "singleton cover", raw, "target", target)
    cover420 = 0
    rows = []
    for m,w in sorted(O.items()):
        f = 0
        for i in bits(m):
            f |= rot(m,-i)
        s = pack_shifts(f)
        k = s.bit_count()
        demand = (1 if m == G else N)*w
        y420 = demand*(420//k)
        assert k*y420 == demand*420
        used = 0
        for i in bits(s):
            a = rot(m,i)
            assert not (a & used)
            used |= a
        rows.append((m,w,s,y420))
        cover420 += y420
    with gzip.open(Path(root)/f"D{D}.json.gz","wt") as o:
        json.dump({"D":D,"den":420,"rows_rep_w_shiftbits_num":rows},o,separators=(",",":"))
    lo, prices = by_size_lower(hist)
    ans = (d,D,len(O),"raw",raw,"homogeneous cover",str(Fraction(cover420,420)),
           "size dual",str(lo),"target",target)
    if lo > target:
        ans += ("obstruction",prices,sorted(hist.items()))
    return ans
'''
(root / "packing.py").write_text(src)
p = runpy.run_path(str(root / "packing.py"))
G, mask, test = p["G"], p["mask"], p["test"]
print("replay directory", str(root), flush=True)
cases = [("logged", 325957321)]
for b in (14, 11, 9, 8, 7, 6, 5, 4):
    cases.append(("one-gap", G ^ mask([*range(b-1), b])))
rng = random.Random(31704)
for b in (9, 8, 7, 6, 5, 4):
    cases.append(("seeded", G ^ mask(rng.sample(range(31), b))))
start = time.monotonic()
for label,D in cases:
    if time.monotonic()-start > 235:
        print("batch stopped before", label,D, flush=True)
        break
    t = time.monotonic()
    try:
        print(label, test(D,root), "seconds",round(time.monotonic()-t,2),flush=True)
    except OverflowError as e:
        print(label, D, "resource cap, no conclusion", e, flush=True)
```
