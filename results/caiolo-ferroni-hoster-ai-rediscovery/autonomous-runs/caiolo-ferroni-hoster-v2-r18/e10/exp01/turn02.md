```python
import os, tempfile, time
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="spike_chow_"))
print("WORK", work, flush=True)
src = r'''
from collections import Counter
from functools import cache
from math import comb, factorial
from fractions import Fraction
import numpy as np
import sympy as sp

ZERO, FULL = -1, -2

@cache
def spike(s):
    e = [1<<i for i in range(s)]
    cols = e + [v ^ ((1<<s)-1) for v in e]
    spaces = [frozenset([0])]
    seen = set(spaces)
    for W in spaces:
        for c in cols:
            if c not in W:
                U = W.union(w^c for w in W)
                if U not in seen:
                    spaces.append(U)
                    seen.add(U)
    records, keys, data, z = [], {}, [], []
    for W in sorted(spaces,key=len):
        r = len(W).bit_length()-1
        mask = sum(1<<j for j,c in enumerate(cols) if c in W)
        line = (3,6,5)
        inside = [j for j,v in enumerate(line) if v in W]
        tr = ZERO if not inside else inside[0] if len(inside)==1 else FULL
        bad = tuple(j for j,v in enumerate(line)
                    if any(c not in W and (c^v) in W for c in cols))
        hist = Counter(t for m,t in records if m & mask == m)
        key = (r,tr,bad,tuple(sorted(hist.items())))
        if key not in keys:
            i = keys[key] = len(keys)
            data.append((r,tr,bad))
            z.append(sorted(hist.items())+[(i,1)])
        records.append((mask,keys[key]))
    assert sum(n for i,n in z[-1]) == len(spaces)
    return data,z

def tdim(x):
    return 0 if x == ZERO else 2 if x == FULL else 1

@cache
def gauss(n,k,q):
    if k==0 or k==n: return 1
    return gauss(n-1,k-1,q) + q**k*gauss(n-1,k,q)

def tables(s,q,o,dmax):
    data,z = spike(s)
    labels = [tuple(range(3)),tuple(range(o))+tuple(range(3,6-o))]
    marked = 6-o
    assert marked<=q+1
    lines = list(range(marked + int(marked < q+1)))
    core = [(0,ZERO)] + [(b,u) for b in range(1,dmax-1)
                         for u in [ZERO]+lines+[FULL]]
    zc = []
    for b,u in core:
        row = []
        for j,(a,v) in enumerate(core):
            if a>b or not (v==ZERO or u==FULL or u==v): continue
            copies = q+1-marked if u==FULL and v==marked else 1
            row.append((j,gauss(b,a,q)*q**(a*(tdim(u)-tdim(v)))*copies))
        zc.append(row)
    blocks = []
    for lab in labels:
        blocks.append([(r-tdim(t),lab[t] if t>=0 else t,
                        frozenset(lab[i] for i in bad)) for r,t,bad in data])
    ranks = np.full((len(core),len(data),len(data)),-1,dtype=np.int16)
    for j,(p,v,B) in enumerate(blocks[0]):
        for k,(a,w,C) in enumerate(blocks[1]):
            for i,(b,u) in enumerate(core):
                dirs = {u,v,w} - {ZERO}
                T = ZERO if not dirs else next(iter(dirs)) if len(dirs)==1 else FULL
                if b and T!=u: continue
                if (T==FULL and (B or C)) or T in B or T in C: continue
                ranks[i,j,k] = b+p+a+tdim(T)
    tops = {b+2:(i,len(data)-1,len(data)-1)
            for i,(b,u) in enumerate(core) if u==FULL}
    assert all(ranks[I]==d+2*(s-2) for d,I in tops.items())
    return ranks,(zc,z,z),tops

def axis_zeta(x,rows,axis):
    a = x.swapaxes(axis,0)
    y = np.empty(a.shape,dtype=object)
    for j,row in enumerate(rows):
        i,n = row[-1]
        assert i==j and n==1
        out = a[j].copy()
        for i,n in row[:-1]:
            if n==1: out += a[i]
            else: out += a[i]*n
        y[j] = out
    return y.swapaxes(axis,0)

def grid(s,q,o,dmax=6):
    ranks,z,tops = tables(s,q,o,dmax)
    R = dmax+2*(s-2)
    n0 = (q**dmax-1)//(q-1)-(q+1)
    # Every maximal flag has an ordered basis witness. A truncated
    # maximal flag extends to an untruncated one. Theorem 4.9 and the
    # descent labeling bound each gamma coefficient by this flag bound.
    bound = factorial(R)*sum(comb(n0,j)*comb(4*s,R-j)
                             for j in range(dmax+1))
    bits = bound.bit_length()+1
    digit = (1<<bits)-1
    prev = np.zeros(ranks.shape,dtype=object)
    cur = np.ones(ranks.shape,dtype=object)
    result = {}
    for k in range(1,R+1):
        for d,I in tops.items():
            if 6<=k<=ranks[I]:
                val = cur[I]
                assert val > 0
                g = []
                for i in range((k-1)//2+1):
                    g.append(val & digit)
                    val >>= bits
                assert val==0 and all(0<a<=bound for a in g)
                result[d,k] = tuple(g)
        if k==R: break
        aug = cur+(prev<<bits)
        a = np.where(ranks==k,aug,0)
        # Zeta transform in the product of the three local flat posets;
        # only matroid flats supplied a nonzero input to this transform.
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

def run(s,q,o):
    import time
    tm = time.monotonic()
    res = grid(s,q,o)
    if (s,q,o)==(4,2,3):
        assert res[3,6]==(3348,68193,99519)
        assert res[3,7]==(1953,72278,230024,51110)
    stat = Counter()
    ratios = []
    for (d,k),g in res.items():
        cert = sturm(g)
        stat[cert] += 1
        if cert!=(0,len(g)-1,0):
            print("RECHECK",s,q,o,d,k,g,cert,flush=True)
        if k==6:
            A,B,C = g
            ratios.append((Fraction(B*B-4*A*C,B*B),d,g))
    print("s,q,overlap",s,q,o,"truncations",len(res),"Sturm",dict(stat),
          "min(D/B^2,d,G)",min(ratios),"secs",round(time.monotonic()-tm,2),
          flush=True)
    return res
'''
(work/"search.py").write_text(src)
import sys, json
sys.path.insert(0,str(work))
from search import run
for q in (2,4,8,16):
    for o in range(max(0,5-q),4):
        res = run(4,q,o)
        (work/f"g_4_{q}_{o}.json").write_text(json.dumps(
            [[d,k,g] for (d,k),g in res.items()]))
```
