```python
from itertools import product
from math import comb
from fractions import Fraction
from collections import Counter
import numpy as np
import sympy as sp

def axis_map(a, i, matrix):
    return np.moveaxis(np.tensordot(np.array(matrix, dtype=object), a, axes=(1, i)), 0, i)

def gamma_tensor(S):
    b = tuple(s.bit_count() for s in S)
    unions = {0}
    for s in S:
        unions |= {t | s for t in unions}
    # Replacing T by the union of neighborhoods contained in T cannot increase the cost.
    constraints = [(t.bit_count(), tuple(i for i,s in enumerate(S) if s & ~t)) for t in unions]
    ranks = {p: min(k + sum(p[i] for i in outside) for k,outside in constraints)
             for p in product(*(range(v+1) for v in b))}
    flats = sorted((h,p) for p,h in ranks.items()
                   if all(v == b[i] or ranks[p[:i]+(v+1,)+p[i+1:]] > h
                          for i,v in enumerate(p)))
    r = ranks[b]
    assert flats[-1] == (r,b)
    done = []
    for h,q in flats:
        # A saturated coordinate carries coefficients of binom(n_i,k), 0 <= k < b_i.
        shape = tuple(v if z == v else 1 for z,v in zip(q,b)) + (r+1,)
        F = np.zeros(shape, dtype=object)
        sums = {}
        if h == 0:
            F[...,0] = 1
        for l,p,Fp in done:
            if l >= h or any(y > z for y,z in zip(p,q)):
                continue
            j = h-l
            if j not in sums:
                sums[j] = np.zeros(shape, dtype=object)
            loc, m = [], 1
            for y,z,v in zip(p,q,b):
                if z == v and y < v:
                    loc.append(slice(y,y+1))
                else:
                    loc.append(slice(None))
                    if z < v:
                        m *= comb(z,y)
            sums[j][tuple(loc)] += m*Fp
        # F = B^{-1}; B_j = (-1)^j (1+x+...+x^j).
        for j,V in sums.items():
            for e in range(j+1):
                F[...,e:] -= (-1)**j * V[...,:r+1-e]
        done.append((h,q,F))
    # H* = F Z, Z_j = (-x)^j (Props. 4.6-4.7).
    H = F.copy()
    for j,V in sums.items():
        H[...,j:] += (-1)**j * V[...,:r+1-j]
    G = []
    for i in range((r-1)//2+1):
        a = H[...,i].copy()
        G.append(a)
        for e in range(r-2*i):
            H[...,i+e] -= comb(r-1-2*i,e)*a
    assert not np.any(H)
    G = np.stack(G, axis=-1)
    # Vandermonde: translate from binom(n_i,k) to binom(n_i-b_i,k).
    for i,v in enumerate(b):
        G = axis_map(G,i,[[comb(v,k-j) if k >= j else 0 for k in range(v)] for j in range(v)])
    return b, tuple(sum(h==j for h,p in flats) for j in range(r+1)), G

def values(G, dims):
    for i,n in enumerate(dims):
        G = axis_map(G,i,[[comb(j,k) for k in range(G.shape[i])] for j in range(n)])
    return G

def differences(V):
    for i,n in enumerate(V.shape):
        V = axis_map(V,i,[[(-1)**((j-k)%2)*comb(j,k) for k in range(n)] for j in range(n)])
    return V

def signs(a):
    return (sum(v<0 for v in a.flat), sum(v==0 for v in a.flat), sum(v>0 for v in a.flat))

def cuts(G, proposed):
    d = G.shape[-1]-1
    rows = G.reshape(-1,d+1)
    rows = rows[np.any(rows != 0,axis=1)]
    def test(c,j):
        a,b = c.numerator,c.denominator
        weights = [a**i*b**(d-i) for i in range(d+1)]
        vals = (-1)**(d-j) * (rows @ np.array(weights,dtype=object))
        return min(vals), vals[0], sum(v==0 for v in vals)
    def good(v):
        return v[0] >= 0 and v[1] > 0
    checks = [test(c,j) for j,c in enumerate(proposed,1)]
    if all(map(good,checks)):
        return list(zip(proposed,checks))
    for lim in (16,40,100):
        found = []
        for c in sorted({-Fraction(a,b) for a in range(1,min(lim,25)+1) for b in range(1,lim+1)}):
            v = test(c,len(found)+1)
            if good(v):
                found.append((c,v))
                if len(found)==d-1:
                    return found
    return None

def run(name,S):
    b,flatcounts,G = gamma_tensor(S)
    zero = (0,)*len(b)
    print(name, "threshold", b, "flat orbits by rank", flatcounts, flush=True)
    print("base gamma", tuple(G[zero]), "Newton gamma signs (-,0,+)",
          [signs(G[...,i]) for i in range(G.shape[-1])], flush=True)
    if G.shape[-1] == 3:
        dims = tuple(2*v-1 for v in b)
        E = values(G,dims)
        P = 4*E[...,0]*E[...,2]
        Q = E[...,1]**2
        D = differences(Q-P)
        print("D: base, Newton signs, minimum positive", D[zero], signs(D),
              min((v for v in D.flat if v>0), default=None))
        CP,CQ = differences(P),differences(Q)
        if all(q>=0 and (q or not p) for p,q in zip(CP.flat,CQ.flat)):
            print("certified global upper bound for 4*g0*g2/g1^2",
                  max(Fraction(p,q) for p,q in zip(CP.flat,CQ.flat) if q>0))
        ratio,idx = max((Fraction(P[i],Q[i]),i) for i in np.ndindex(dims))
        print("largest doubled-grid ratio", ratio, "at", tuple(v+j for v,j in zip(b,idx)),
              "gamma", tuple(E[idx]))
        print("quadratic cut", cuts(G,[Fraction(-1,3)]), flush=True)
    else:
        E = values(G,b)
        t = sp.Symbol("t")
        hist = Counter()
        for idx in np.ndindex(b):
            p = sp.Poly.from_list(list(E[idx])[::-1],t,domain=sp.QQ)
            sq = p.sqf_part()
            st = sq.sturm()
            def variations(vals):
                s = [sp.sign(v) for v in vals if v]
                return sum(a!=b for a,b in zip(s,s[1:]))
            vl = variations([f.LC()*(-1)**f.degree() for f in st])
            vr = variations([f.eval(0) for f in st])
            hist[(p.degree(),sq.degree(),vl,vr)] += 1
            if vl-vr != sq.degree() and p.eval(0) != 0:
                print("candidate sizes", tuple(v+j for v,j in zip(b,idx)),
                      "gamma", tuple(E[idx]), "squarefree Sturm", vl,vr)
                break
        print("grid Sturm (degree,squarefree degree,V(-inf),V(0))",dict(hist))
        print("quartic cuts (cut,(minimum signed scaled value,base value,zero rows))",
              cuts(G,[Fraction(-1),Fraction(-1,4),Fraction(-1,22)]),flush=True)

A,B,C = 3,12,48
run("six slots, five classes",(A,B,C,A|B,B|C))
run("six slots, six classes",(A,B,C,A|B,B|C,C|A))
run("nine slots, four classes",(3,31,3|32|64|128,511))
```
