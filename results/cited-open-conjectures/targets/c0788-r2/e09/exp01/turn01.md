```python
import io
import math
import os
import tempfile
import zipfile
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
import numpy as np

T = math.comb(29, 15)
neg = (-np.arange(5)) % 5

def projected_counts(heights):
    h = np.zeros((16, 15), dtype=np.int64)
    h[0, 0] = 1
    for y in heights:
        h[1:] += np.roll(h[:-1], y, axis=1)
    v = h[15]
    assert int(v.sum()) == T
    return tuple(map(int, (v[0], v[::3].sum(), v[::5].sum())))

def exact_N(points):
    assert len(set(points)) == len(points) == 29
    h = np.zeros((16, 15, 15), dtype=np.int64)
    h[0, 0, 0] = 1
    for x, y in points:
        h[1:] += np.roll(h[:-1], (x, y), axis=(1, 2))
    assert int(h[15].sum()) == T
    return int(h[15, 0, 0])

A = [(x, y) for y in (0, 1) for x in range(1, 15)] + [(0, 2)]
N = exact_N(A)
scores = []
for a, b in [(1, i) for i in range(3)] + [(0, 1)]:
    for c, d in [(1, i) for i in range(5)] + [(0, 1)]:
        p, p3, p5 = projected_counts(
            [(10*(a*x+b*y) + 6*(c*x+d*y)) % 15 for x, y in A])
        scores.append(24*p - 4*p3 - 6*p5 + T)
assert N == 14 and sum(scores) == 360*N
print("Control: rows 0,1 both x=1..14, plus (0,2); N, vertical (P15,P3,P5),"
      " vertical score, sum of 24 scores:",
      N, projected_counts([y for x,y in A]), scores[-1], sum(scores), flush=True)

types = [[] for _ in range(30)]
residual = [[] for _ in range(30)]
for a, b, c in combinations_with_replacement(range(16), 3):
    q = a+b+c
    if q > 29:
        continue
    m = np.zeros((16, 3), dtype=np.int64)
    for i in range(a+1):
        for j in range(min(b, 15-i)+1):
            w = math.comb(a, i)*math.comb(b, j)
            for k in range(min(c, 15-i-j)+1):
                m[i+j+k, (j+2*k) % 3] += w*math.comb(c, k)
    assert all(int(s) == math.comb(q, k) for k,s in enumerate(m.sum(axis=1)))
    types[q].append((a,b,c))
    residual[q].append(m.sum(axis=1) - 3*m.min(axis=1))

residual = [np.array(x, dtype=np.int64) for x in residual]
ids = [np.array([256*a+16*b+c for a,b,c in ts], dtype=np.uint16) for ts in types]
multiplicity = [np.array([1 if a==c else 3 if a==b or b==c else 6 for a,b,c in ts],
                         dtype=np.int64) for ts in types]
peak = [np.array([c for a,b,c in ts], dtype=np.uint8) for ts in types]

@lru_cache(maxsize=96)
def half(spec):
    if not spec:
        h = np.zeros((1,16,5), dtype=np.int64)
        h[0,0,0] = 1
        return h, np.ones(1, dtype=np.int64), np.zeros(1, dtype=np.uint8), np.empty((1,0), dtype=np.uint16)
    j,q = spec[-1]
    h, ways, mx, ix = half(spec[:-1])
    d = len(types[q])
    out = np.zeros((len(h), d, 16, 5), dtype=np.int64)
    for k in range(min(15,q)+1):
        coeff = residual[q][:,k]
        if coeff.any():
            z = np.roll(h[:,:16-k], (j*k)%5, axis=2)
            out[:,:,k:,:] += z[:,None,:,:] * coeff[None,:,None,None]
    return (out.reshape(-1,16,5),
            (ways[:,None]*multiplicity[q]).ravel(),
            np.maximum(mx[:,None],peak[q]).ravel(),
            np.column_stack((np.repeat(ix,d,axis=0),np.tile(ids[q],len(ix)))))

perms = [tuple((a*j+b)%5 for j in range(5)) for a in range(1,5) for b in range(5)]
seen = set()
reps = []
for cuts in combinations_with_replacement(range(30), 4):
    v = (0,) + cuts + (29,)
    q = tuple(y-x for x,y in zip(v,v[1:]))
    if q not in seen:
        orbit = {tuple(q[i] for i in p) for p in perms}
        seen.update(orbit)
        reps.append((min(orbit),len(orbit)))
assert len(seen) == math.comb(33,4)

stats = Counter()
by_peak = Counter()
ordered_by_peak = Counter()
tmp = tempfile.mkdtemp(prefix="harborth15_")
archive = os.path.join(tmp,"surviving_templates.zip")
with zipfile.ZipFile(archive,"w",compression=zipfile.ZIP_DEFLATED,compresslevel=1) as store:
    for q,orbit in reps:
        h = np.zeros((16,5), dtype=np.int64)
        h[0,0] = 1
        for j,n in enumerate(q):
            for _ in range(n):
                h[1:] += np.roll(h[:-1],j,axis=1)
        p5 = int(h[15,0])
        assert int(h[15].sum()) == T
        threshold = 6*p5 - T

        ds = [len(types[n]) for n in q]
        def split_cost(I):
            return math.prod(ds[j] for j in I) + math.prod(ds[j] for j in range(5) if j not in I)
        I = min(combinations(range(5),2),key=split_cost)
        J = tuple(sorted(set(range(5))-set(I),key=ds.__getitem__))
        I = tuple(sorted(I,key=ds.__getitem__))
        L,wl,ml,il = half(tuple((j,q[j]) for j in I))
        R,wr,mr,ir = half(tuple((j,q[j]) for j in J))

        # L @ dual.T equals 8*B + 12*B0. All products and sums are int64.
        rev = R[:,::-1,:]
        dual = 8*rev.sum(axis=2,keepdims=True) + 12*rev[:,:,neg]
        costs = L.reshape(-1,80) @ np.ascontiguousarray(dual.reshape(-1,80)).T
        li,ri = np.nonzero(costs >= threshold)
        stats["templates"] += costs.size
        stats["bound_surviving_templates"] += len(li)
        stats["bound_equality_templates"] += int(np.count_nonzero(costs == threshold))
        stats["all_labeled_row_profiles"] += orbit*int(wl.sum())*int(wr.sum())
        if not len(li):
            continue
        ways = wl[li]*wr[ri]
        mx = np.maximum(ml[li],mr[ri])
        stats["bound_surviving_labeled_profiles"] += orbit*int(ways.sum())
        for s in np.unique(mx):
            mask = mx == s
            by_peak[int(s)] += int(mask.sum())
            ordered_by_peak[int(s)] += orbit*int(ways[mask].sum())

        # A full row is already an exact 15-point zero sum; archive all other survivors.
        nf = mx < 15
        li,ri = li[nf],ri[nf]
        if len(li):
            table = np.empty((len(li),5), dtype="<u2")
            table[:,I] = il[li]
            table[:,J] = ir[ri]
            buf = io.BytesIO()
            np.save(buf,table,allow_pickle=False)
            store.writestr("_".join(map(str,q))+".npy",buf.getvalue())
            stats["archived_templates"] += len(li)
            stats["archived_orderings_before_global_symmetry"] += int(ways[nf].sum())

assert stats["all_labeled_row_profiles"] == math.comb(43,14)-15*math.comb(27,14)
print("T =",T,"; affine mod-5 block-total orbits =",len(reps))
print("Template counts use one representative per block-total orbit,"
      " without dividing by its stabilizer. Labeled counts restore all orbit weights.")
for k,v in sorted(stats.items()):
    print(k,v)
print("max_row : (surviving templates, surviving labeled profiles)")
print({s:(by_peak[s],ordered_by_peak[s]) for s in sorted(by_peak)})
print("Archive:",archive,"bytes:",os.path.getsize(archive),
      "; columns j=0..4, sorted triple (a,b,c) encoded as 256*a+16*b+c.")
```
