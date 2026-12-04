```python
from fractions import Fraction as Q
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

n, N = 6, 64
F = 0x8007135715371ffe
T = [n - 2*x.bit_count() for x in range(N)]
walsh = [sum((1-2*((F>>x)&1)) * (-1)**((x&s).bit_count()%2)
             for x in range(N)) for s in range(N)]
print("degree, mean, singleton sum:",
      max(s.bit_count() for s in range(N) if walsh[s]),
      Q(walsh[0],N), Q(sum(walsh[1<<i] for i in range(n)),N))

def spaces(U=(0,), piv=0):
    yield U,piv
    for j in range(piv.bit_length(),n):
        for v in range(1<<j,2<<j):
            if v&piv == 0:
                yield from spaces(U+tuple(x^v for x in U),piv|(1<<j))

cols, flags, codes = [], [], []
counts = Counter()
for U,piv in spaces():
    axis = all(u&piv == u for u in U)
    for a in range(N):
        if a&piv: continue
        xs = tuple(a^u for u in U)
        m = sum(1<<x for x in xs)
        counts[len(xs)] += 1
        if F&m not in (0,m): continue
        cols.append(xs)
        flags.append(axis)
        codes.append(m)
print("all flats by size", sorted(counts.items()))
print("monochromatic flats by (size,axis)", sorted(Counter((len(x),a) for x,a in zip(cols,flags)).items()))

def make_lp(axis):
    ids = [j for j in range(len(cols)) if not axis or flags[j]]
    rs, ptr = [], [0]
    for j in ids:
        rs.extend(cols[j])
        ptr.append(len(rs))
    M = csc_matrix((np.ones(len(rs)),rs,ptr),shape=(N,len(ids)))
    return ids,M

def solve(axis,shift,lp,show=False):
    ids,M = lp
    cost = []
    for j in ids:
        xs = cols[j]
        if axis:
            c = len(xs)*(n-(len(xs).bit_length()-1))
        else:
            s = sum(T[x^shift] for x in xs)
            c,r = divmod(s*s,len(xs))
            assert r == 0
        cost.append(c)
    ans = linprog(cost,A_eq=M,b_eq=np.ones(N),bounds=(0,None),method="highs-ds")
    assert ans.success,ans.message
    dual = [Q(float(v)).limit_denominator(10**6) for v in ans.eqlin.marginals]
    primal = [(j,Q(float(l)).limit_denominator(10**6),c)
              for j,l,c in zip(ids,ans.x,cost) if l>1e-8]
    cover = [Q(0)]*N
    for j,l,c in primal:
        assert l>0
        for x in cols[j]: cover[x]+=l
    assert cover == [1]*N
    assert all(sum(dual[x] for x in cols[j])<=c for j,c in zip(ids,cost))
    v = sum(l*c for j,l,c in primal)/N
    assert v == sum(dual)/N
    if show:
        print("axis" if axis else "affine (mean-square columns)", "shift",shift,
              "optimum",v)
        print("primal (point-set hexadecimal mask, lambda):",
              " ".join(f"{codes[j]:x}:{l}" for j,l,_ in primal))
        print("dual point weights in input order:", " ".join(map(str,dual)))
    return v

axis_lp,aff_lp = make_lp(True),make_lp(False)
solve(True,0,axis_lp,True)
solve(False,0,aff_lp,True)
# Complementing every input negates T and leaves conditional-mean squares unchanged.
vals = [solve(False,h,aff_lp) for h in range(N//2)]
print("affine optima for all orientations (mod global reversal):",sorted(Counter(vals).items()))
worst = max(vals)
print("worst shifts:",[h for h,v in enumerate(vals) if v==worst])
if vals[0] != worst:
    solve(False,vals.index(worst),aff_lp,True)
```
