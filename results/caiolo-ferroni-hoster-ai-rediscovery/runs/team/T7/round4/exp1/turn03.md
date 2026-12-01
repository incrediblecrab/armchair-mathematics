```python
from itertools import combinations, permutations, product
from collections import Counter
from fractions import Fraction
import numpy as np

def weights(q):
    W = np.zeros((1 << q, 3), dtype=np.int64)
    for s in range(16):
        if s & (s >> 1):
            continue
        v = (1 << q) - 1 - s
        u = v
        while True:
            W[u,s.bit_count()] += (-1)**((u ^ v).bit_count())
            if not u:
                break
            u = (u-1) & v
    return W
W4,W5 = weights(4),weights(5)
fano = sorted({(1<<(i-1))|(1<<(j-1))|(1<<((i^j)-1))
               for i,j in combinations(range(1,8),2)})
specs = [
    ("intersecting lines", [31,225], tuple(range(8)), 39),
    ("Fano+copy", fano, tuple(range(7))+(0,), 43),
    ("doubled classes", [], (0,0,1,1,2,2,3,3), 85)
]
def rank0(lines,cls):
    def dual(s):
        v = 0
        for i,k in enumerate(cls):
            if (s>>i)&1:
                v |= 1<<k
        return min(v.bit_count(),2) if v.bit_count()<3 or any(v&L==v for L in lines) else 3
    r = np.array([s.bit_count()-3+dual(255^s) for s in range(256)],dtype=np.int64)
    return np.concatenate([r,r+1])
def add(r,h):
    return np.concatenate([r,np.minimum(r+1,r[np.arange(len(r))|256|(1<<h)])])
def positions(v):
    return [i for i in range(v.bit_length()) if (v>>i)&1]
def prefixes(K):
    inside,outside = positions(K),positions(255^K)
    orders = [a+(8,)+b for a in permutations(inside) for b in permutations(outside)]
    result = {}
    for h in range(511):
        poss = set()
        for order in orders:
            z = 0
            for i in order:
                if not (h>>i)&1:
                    break
                z |= 1<<i
            poss.add(z)
        result[h] = sorted(poss)
    return result
def calculate(r,pref,dirs):
    n = len(r).bit_length()-1
    flat = np.ones(len(r),dtype=bool)
    for i in range(n):
        b = 1<<i
        v = r.reshape(-1,2*b)
        flat.reshape(-1,2*b)[:,:b] &= v[:,:b] < v[:,b:]
    flat[-1]=False
    fs = np.flatnonzero(flat)
    rr = r[fs]
    F = np.zeros((len(fs),32),dtype=np.int64)
    F[0,0] = 1
    for j in range(1,6):
        lo,hi = np.flatnonzero(rr<j),np.flatnonzero(rr==j)
        subs = ((fs[hi,None]&fs[lo])==fs[lo]).astype(np.int64)
        b = 1<<(j-1)
        F[hi,b:2*b] = subs @ F[lo,:b]
    full = tuple(map(int,F.sum(axis=0)@W5))
    X = fs[rr<5]
    pieces = F[rr<5,:16] @ W4
    local = {}
    for H in fs[rr==5]:
        H=int(H)
        old = H&511
        # A non-full line meeting H at a new point has a single distinguished
        # clone. Its identity does not affect the contribution of this H.
        sing = tuple(sorted({h for j,h in enumerate(dirs,9)
                             if H&(1<<j) and not (old&(1<<8) and old&(1<<h))}))
        Z = np.array(pref[old])
        sub = (H&X)==X
        v = (r[Z[:,None]|X[sub]] < 5).astype(np.int64) @ pieces[sub]
        for z,g in zip(Z,v):
            key = (old,sing,int(z))
            val = tuple(map(int,g))
            assert local.setdefault(key,val)==val
    return full,local
def dif(vals,u):
    out = [0,0,0]
    j = u
    while True:
        sign = (-1)**((u^j).bit_count())
        for i in range(3):
            out[i] += sign*vals[j][i]
        if not j:
            break
        j = (j-1)&u
    return tuple(out)
def value(g,i,d):
    a,b,c = g
    return d*d*a-d*i*b+i*i*c

global_coeffs,global_bases,global_full = set(),set(),set()
for name,lines,cls,K in specs:
    base = rank0(lines,cls)
    pref = prefixes(K)
    base_calc = calculate(base,pref,())
    singles = {h:calculate(add(base,h),pref,(h,)) for h in range(8)}
    coeffs,bases,fcoeffs = set(),set(),set()
    witness,basew = {},{}
    n_templates = 0
    for h,k in combinations(range(8),2):
        vs = [base_calc,singles[h],singles[k],calculate(add(add(base,h),k),pref,(h,k))]
        for u in range(4):
            fcoeffs.add(dif([v[0] for v in vs],u))
        for key in vs[3][1]:
            old,sing,z = key
            forced = (int(h in sing) | (int(k in sing)<<1))
            available = 3^forced
            vals = {j:vs[forced|j][1][key] for j in range(4) if j & ~available == 0}
            n_templates+=1
            bases.add(vals[0])
            basew.setdefault(vals[0],(h,k,key))
            for u in vals:
                g = dif(vals,u)
                coeffs.add(g)
                witness.setdefault(g,(h,k,key,u,tuple(sorted(vals.items()))))
            # Independent check at two copies on both lines for one pair.
        if (h,k)==(0,1):
            g22,l22 = calculate(add(add(add(add(base,h),h),k),k),pref,(h,h,k,k))
            assert set(l22)==set(vs[3][1])
            for key,actual in l22.items():
                sing = key[1]
                forced = int(h in sing) | (int(k in sing)<<1)
                vals = {j:vs[forced|j][1][key] for j in range(4) if not j & forced}
                calc = sum((2**j.bit_count())*np.array(dif(vals,j)) for j in vals)
                assert tuple(calc)==actual
    nz = coeffs-{(0,0,0)}
    nb = bases-{(0,0,0)}
    global_bases.update(nb)
    global_coeffs.update(nz)
    global_full.update(fcoeffs)
    print(name,"(pair,H-template,prefix) count",n_templates,
          "distinct nonzero local baseline / coefficient triples",len(nb),len(nz),
          "full coeff extrema at -1/10",min(value(g,1,10) for g in fcoeffs),
          max(value(g,1,10) for g in fcoeffs))
    print("local coefficient component minima",tuple(min(g[j] for g in nz) for j in range(3)),
          "worst 100Q(-1/10)",max((value(g,1,10),g) for g in nz),
          "worst baseline",max((value(g,1,10),g) for g in nb),flush=True)
    for g in sorted(nz,key=lambda g:value(g,1,10),reverse=True)[:3]:
        print("  coefficient",g,"example",witness[g])
    print("zero baseline with nonzero higher coefficients allowed; ignore zero S when testing strict cuts")
for title,polys in [("local bases",global_bases),("all local coefficients",global_coeffs),
                    ("all full coefficients",global_full)]:
    cuts = [Fraction(-i,d) for d in range(1,151) for i in range(1,d+1)
            if Fraction(i,d).denominator==d and all(value(g,i,d)<0 for g in polys)]
    print(title,"distinct",len(polys),"strict common cuts through denominator 150:",
          (max(cuts),min(cuts),min(cuts,key=lambda q:q.denominator)) if cuts else None,
          "100Q(-1/10) max",max(value(g,1,10) for g in polys),flush=True)
```

