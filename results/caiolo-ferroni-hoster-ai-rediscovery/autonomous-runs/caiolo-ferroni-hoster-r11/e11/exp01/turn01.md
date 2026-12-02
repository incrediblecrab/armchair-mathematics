```python
from itertools import combinations, combinations_with_replacement, product
from fractions import Fraction
from math import comb, factorial
import numpy as np
import sympy as sp

def experiment(name, blocks):
    n = sum(blocks)
    edges = [(i,j) for i,j in combinations(range(n),2)
             if len(blocks)==1 or i < blocks[0] <= j]
    d = [sum(i in e for e in edges) for i in range(n)]
    r, s = len(edges), (len(edges)-1)//2
    axes = tuple(range(n))
    ix = np.ogrid[tuple(slice(0,v+1) for v in d)]
    rk = np.full(tuple(v+1 for v in d), r, dtype=np.int16)
    for mask in range(1<<n):
        U = {i for i in axes if mask >> i & 1}
        bound = sum(i in U or j in U for i,j in edges) + sum(ix[i] for i in axes if i not in U)
        np.minimum(rk, bound, out=rk)
    flat = np.ones_like(rk, dtype=bool)
    for i in axes:
        a = flat.swapaxes(0,i)
        b = rk.swapaxes(0,i)
        a[:-1] &= b[:-1] < b[1:]
    print(name, "flat types by rank", np.bincount(rk[flat]).tolist(), flush=True)

    # For a partial coordinate a<d, a flat has exactly a elements there.
    # For a full coordinate, index d+k stores the coefficient of binom(m-d,k).
    ext = np.ix_(*[np.minimum(np.arange(2*v),v) for v in d])
    level = np.where(flat,rk,-1)[ext]
    f = np.zeros(level.shape+(s+1,), dtype=np.int64)
    f[(0,)*n+(0,)] = 1
    cap = np.iinfo(np.int64).max
    def norm(a):
        return max(abs(int(a.min())),abs(int(a.max())))
    for j in range(r):
        z = np.zeros_like(f)
        sel = level==j
        z[sel] = f[sel]
        # Product downset transform. Vandermonde gives the partial-to-full
        # entry [binom(m-d,k)] binom(m,a) = binom(d,a-k).
        for i,v in enumerate(d):
            if z.dtype != object and norm(z)*(1<<v) > cap:
                z = z.astype(object)
            u = z.swapaxes(0,i)
            for a in range(v-1,-1,-1):
                for b in range(a+1,v):
                    u[b] += comb(b,a)*u[a]
                for k in range(a+1):
                    u[v+k] += comb(v,a-k)*u[a]
        if f.dtype != object and (z.dtype==object or norm(f)+2*(s+1)*norm(z)>cap):
            f, z = f.astype(object), z.astype(object)
        # Forward substitution for F*=K^{-1}. At the top compute F*B
        # directly: B_l-K_l ends at x^(l-1), rather than at x^l.
        for q in range(j+1,r+1):
            sel = level==q
            width = q-j+1-(q==r)
            p = z[sel].cumsum(axis=-1)
            if width <= s:
                p[:,width:] -= p[:,:-width].copy()
            f[sel] += (-1)**(q-j+1)*p
    C = f[tuple(slice(v,None) for v in d)].astype(object)
    del f
    for i in range(s+1):
        for j in range(i+1,s+1):
            C[...,j] -= comb(r-1-2*i,j-i)*C[...,i]
    base = tuple(map(int,C[(0,)*n]))
    spanning = np.argwhere(rk==r)
    def mobius(m):
        a = np.ones(len(spanning),dtype=object)
        for i,v in enumerate(d):
            w = [(-1)**k*comb(m[i],k) for k in range(v)]
            w.append((-1)**v*comb(m[i]-1,v-1))
            a *= np.array(w,dtype=object)[spanning[:,i]]
        return (-1)**r*sum(a)
    assert base[0]==mobius(d)
    rows = C.reshape(-1,s+1)
    rows = rows[np.any(rows!=0,axis=1)]
    print(name,"base Gamma",base,"nonzero Newton-basis rows",len(rows),flush=True)

    # Seek the same exact sign separators for every nonnegative size vector.
    probes = sorted({Fraction(a,b) for a in (1,2,3,4,5,7,9,12,16,24,32)
                     for b in (1,2,3,4,5,6,7,8,10,12,16,20,24,32,48,64,96,128,256,512,1024,2048,4096)})
    cert = []
    if min(rows[:,0])>=0 and base[0]>0:
        for t in probes:
            if len(cert)==s-1:
                break
            a,b = t.numerator,t.denominator
            weights = np.array([(-a)**i*b**(s-i) for i in range(s+1)],dtype=object)
            vals = (-1)**(len(cert)+1)*(rows@weights)
            if min(vals)>=0 and vals[0]>0:
                cert.append((str(t),int(min(vals)),int(vals[0])))
    print(name,"separators (magnitude, min signed row, signed base)",cert,
          "endpoint minima",int(min(rows[:,0])),int(min(rows[:,-1])),
          "universal",len(cert)==s-1 and min(rows[:,-1])>=0 and base[-1]>0,flush=True)

    # Convert the Newton interpolant to integer-scaled ordinary monomials
    # in m_v-d_v, so substitution t^w (including w=0) just groups exponents.
    A,scale = C,1
    for i,v in enumerate(d):
        L = factorial(v-1)
        scale *= L
        u = A.swapaxes(0,i)
        out = np.zeros_like(u)
        fall = [1]
        for k in range(v):
            for h,c in enumerate(fall):
                out[h] += (c*(L//factorial(k)))*u[k]
            fall = [a-k*b for a,b in zip([0]+fall,fall+[0])]
        A = out.swapaxes(0,i)
    exps = np.array(list(np.ndindex(*d)),dtype=np.int16)
    A = A.reshape(-1,s+1)
    keep = np.any(A!=0,axis=1)
    A,exps = A[keep],exps[keep]
    groups = [list(combinations_with_replacement(range(4),b)) for b in blocks]
    y = sp.Symbol("y")
    counts = [0,0,0]
    minlead = [None]*(s-1)
    for part in product(*groups):
        if len(blocks)==2 and blocks[0]==blocks[1] and part[0]>part[1]:
            continue
        w = sum(part,())
        e = exps@w
        P = np.zeros((int(e.max())+1,s+1),dtype=object)
        np.add.at(P,e,A)
        counts[0] += 1
        for i in range(1,s):
            D = np.convolve(P[:,i],P[:,i])-np.convolve(P[:,i-1],P[:,i+1])
            lead = next((int(c) for c in D[::-1] if c),0)
            lead = Fraction(lead,scale**2)
            minlead[i-1] = lead if minlead[i-1] is None else min(minlead[i-1],lead)
            if lead<0:
                print("NEGATIVE LEADING TERM",name,w,i,lead,flush=True)
        for t in (2,17):
            vals = np.zeros(s+1,dtype=object)
            for row in P[::-1]:
                vals = t*vals+row
            assert all(v%scale==0 for v in vals)
            g = [int(v//scale) for v in vals]
            pol = sp.Poly.from_list(g[::-1],y,domain=sp.ZZ).sqf_part()
            nr = pol.count_roots(-sp.oo,0)
            counts[1] += 1
            if nr != pol.degree():
                counts[2] += 1
                print("ROOT FAILURE",name,[v+t**a for v,a in zip(d,w)],g,nr,flush=True)
            if w==tuple(tuple(k%4 for k in range(b)) for b in blocks):
                pass
            if counts[0]==2 and t==17:
                m = [v+t**a for v,a in zip(d,w)]
                assert g[0]==mobius(m)
                print(name,"unequal-size check",m,g,"distinct negative Gamma roots",nr,flush=True)
    print(name,"(weight orbits, finite Sturm tests, failures)",counts,
          "minimum actual leading coefficients of log-concavity differences",
          list(map(str,minlead)),flush=True)

for name,blocks in [("K33",(3,3)),("K5",(5,)),("K34",(3,4))]:
    experiment(name,blocks)
```
