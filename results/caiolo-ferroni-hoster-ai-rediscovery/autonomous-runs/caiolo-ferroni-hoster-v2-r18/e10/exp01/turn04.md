```python
from collections import Counter
from functools import cache
from fractions import Fraction
from math import comb, factorial
from time import monotonic
import numpy as np
import sympy as sp

ZERO, FULL = -1, -2

@cache
def spike(s):
    e = [1 << i for i in range(s)]
    cols = e + [v ^ ((1 << s)-1) for v in e]
    spaces = [frozenset([0])]
    seen = set(spaces)
    for W in spaces:
        for c in cols:
            if c not in W:
                U = W.union(w ^ c for w in W)
                if U not in seen:
                    seen.add(U)
                    spaces.append(U)
    records, keys, data, z = [], {}, [], []
    for W in sorted(spaces, key=len):
        r = len(W).bit_length()-1
        mask = sum(1 << j for j,c in enumerate(cols) if c in W)
        line = (3,6,5)
        inside = [j for j,v in enumerate(line) if v in W]
        tr = ZERO if not inside else inside[0] if len(inside)==1 else FULL
        bad = tuple(j for j,v in enumerate(line)
                    if any(c not in W and (c ^ v) in W for c in cols))
        hist = Counter(t for m,t in records if m & mask == m)
        key = (r,tr,bad,tuple(sorted(hist.items())))
        if key not in keys:
            i = keys[key] = len(keys)
            data.append((r,tr,bad))
            z.append(tuple(hist.items())+((i,1),))
        records.append((mask,keys[key]))
    assert sum(n for i,n in z[-1]) == len(spaces)
    return data,z

def dim(u):
    return 0 if u==ZERO else 2 if u==FULL else 1

@cache
def gauss(n,k,q):
    if k==0 or k==n:
        return 1
    return gauss(n-1,k-1,q) + q**k * gauss(n-1,k,q)

def tables(s,q,o):
    data,z = spike(s)
    marked = 6-o
    assert marked <= q+1
    labels = [tuple(range(3)),tuple(range(o))+tuple(range(3,marked))]
    lines = list(range(marked + int(marked < q+1)))
    core = [(0,ZERO)] + [(b,u) for b in range(1,5)
                         for u in [ZERO]+lines+[FULL]]
    zc = []
    for b,u in core:
        row = []
        for j,(a,v) in enumerate(core):
            if a>b or not (v==ZERO or u==FULL or u==v):
                continue
            copies = q+1-marked if u==FULL and v==marked else 1
            row.append((j,gauss(b,a,q)*q**(a*(dim(u)-dim(v)))*copies))
        zc.append(row)
    blocks = [[(r-dim(t),lab[t] if t>=0 else t,
                frozenset(lab[i] for i in bad)) for r,t,bad in data]
              for lab in labels]
    ranks = np.full((len(core),len(data),len(data)),-1,dtype=np.int16)
    for j,(p,v,B) in enumerate(blocks[0]):
        for k,(a,w,C) in enumerate(blocks[1]):
            for i,(b,u) in enumerate(core):
                dirs = {u,v,w} - {ZERO}
                T = ZERO if not dirs else next(iter(dirs)) if len(dirs)==1 else FULL
                if b and T!=u:
                    continue
                if (T==FULL and (B or C)) or T in B or T in C:
                    continue
                ranks[i,j,k] = b+p+a+dim(T)
    tops = {b+2:(i,len(data)-1,len(data)-1)
            for i,(b,u) in enumerate(core) if u==FULL}
    assert all(ranks[I]==d+2*(s-2) for d,I in tops.items())
    return ranks,(zc,z,z),tops

def axis_zeta(x,rows,axis):
    a = x.swapaxes(axis,0)
    y = np.empty(a.shape,dtype=object)
    for j,row in enumerate(rows):
        assert row[-1]==(j,1)
        out = a[j].copy()
        for i,n in row[:-1]:
            if n==1:
                out += a[i]
            else:
                out += a[i]*n
        y[j] = out
    return y.swapaxes(axis,0)

def grid(s,q,o):
    ranks,z,tops = tables(s,q,o)
    R = 6+2*(s-2)
    n0 = (q**6-1)//(q-1)-(q+1)
    bound = factorial(R)*sum(comb(n0,j)*comb(4*s,R-j) for j in range(7))
    bits = bound.bit_length()+1
    digit = (1<<bits)-1
    prev = np.zeros(ranks.shape,dtype=object)
    cur = np.ones(ranks.shape,dtype=object)
    result = {}
    for k in range(1,R+1):
        for d,I in tops.items():
            if 6<=k<=ranks[I]:
                val = cur[I]
                g = []
                for i in range((k-1)//2+1):
                    g.append(val & digit)
                    val >>= bits
                assert val==0 and all(0<a<=bound for a in g)
                result[d,k] = tuple(g)
        if k==R:
            break
        # F*_k=(1+x)H*_k+x H*_{k-1} for the rank-k truncation.
        # H*_{k+1}(y)=sum_{w<=y, rk(w)=k} F*(w)-F*_k(y).
        # In gamma coordinates the first identity is cur + t*prev.
        aug = cur+(prev<<bits)
        a = np.where(ranks==k,aug,0)
        for axis in (2,1,0):
            a = axis_zeta(a,z[axis],axis)
        nxt = np.where(ranks>k,a-aug,0)
        prev,cur = cur,nxt
    return result

t = sp.Symbol("t")
def sturm(g):
    P = sp.Poly.from_list(list(reversed(g)),t,domain=sp.QQ)
    seq = P.sturm()
    def V(signs):
        v = [a for a in signs if a]
        return sum(a!=b for a,b in zip(v,v[1:]))
    return (P.gcd(P.diff()).degree(),
            V([(-1)**h.degree()*sp.sign(h.LC()) for h in seq]),
            V([sp.sign(h.eval(0)) for h in seq]))

def ratio(g):
    a,b,c = g
    return Fraction(b*b-4*a*c,b*b)

data, certs = {}, Counter()
start = monotonic()
for s in (4,5,6):
    for q in (2,4,8,16):
        for o in range(max(0,5-q),4):
            res = grid(s,q,o)
            if (s,q,o)==(4,2,3):
                assert res[3,6]==(3348,68193,99519)
                assert res[3,7]==(1953,72278,230024,51110)
            for (d,r),g in res.items():
                key = (s,q,o,d,r)
                data[key] = g
                cert = sturm(g)
                certs[cert] += 1
                if cert != (0,len(g)-1,0):
                    print("RECHECK", key, g, cert, flush=True)
        print("finished s,q",s,q,"cumulative cases",len(data),
              "seconds",round(monotonic()-start,1),flush=True)

expected = {(s,q,o,d,r) for s in (4,5,6) for q in (2,4,8,16)
            for o in range(max(0,5-q),4) for d in range(3,7)
            for r in range(6,d+2*(s-2)+1)}
assert set(data)==expected
print("total",len(data),"by rank",sorted(Counter(k[-1] for k in data).items()))
print("Sturm (gcd degree,V(-inf),V(0))",sorted(certs.items()))
six = sorted((ratio(g),key,g) for key,g in data.items() if key[-1]==6)
print("rank-six extrema (ratio, (s,q,o,d,r), G)",six[0],six[-1])
for q in (2,4,8,16):
    print("q",q,"rank-six minimum",next(v for v in six if v[1][1]==q))
diffs,changes = Counter(), Counter()
for (s,q,o,d,r),g in data.items():
    if (s,q,o+2,d,r) in data:
        g1,g2 = data[s,q,o+1,d,r],data[s,q,o+2,d,r]
        diffs[r,all(a+c==2*b for a,b,c in zip(g,g1,g2))] += 1
    if r==6 and (s,q,o+1,d,r) in data:
        a,b = ratio(data[s,q,o+1,d,r]),ratio(g)
        changes[(a>b)-(a<b)] += 1
print("affine-overlap second-difference tests",sorted(diffs.items()))
print("signs of rank-six change in D/B^2 under increasing overlap",sorted(changes.items()))
```
