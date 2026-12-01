```python
from itertools import product
from math import comb
from fractions import Fraction
from collections import Counter, defaultdict
import numpy as np

I = range(4)
rows = defaultdict(set)
cells = defaultdict(Counter)
checkpoints = {
    (1,2,2,4): (1219001,337781974,5469604392,12037143477,2169140538),
    (1,2,3,5): (26971872,31092693172,1457626520331,10702747752581,14372538675427,1818363152169),
}

def compute(v):
    start = [sum(v[:i]) for i in range(5)]
    V = [tuple(range(start[i],start[i+1])) for i in I]
    S = [V[i]+V[(i+1)%4] for i in I]
    c = tuple(map(len,S))
    box = list(product(*(range(ci+1) for ci in c)))

    def matching_rank(k):
        left = [i for i in I for _ in range(k[i])]
        owner = [-1]*sum(v)
        def augment(e, seen):
            for slot in S[left[e]]:
                if slot in seen:
                    continue
                seen.add(slot)
                if owner[slot] < 0 or augment(owner[slot],seen):
                    owner[slot] = e
                    return True
            return False
        return sum(augment(e,set()) for e in range(len(left)))

    R = {k: matching_rank(k) for k in box}
    blocked = {h: tuple(i for i in I if h[i]<c[i] and
                        R[h[:i]+(h[i]+1,)+h[i+1:]] == R[h]) for h in box}
    W = {}
    for i in I:
        for h in range(c[i]):
            shape = [1]*5
            shape[i] = c[i]
            W[i,h] = np.array([comb(c[i],h-a) if a<=h else 0
                               for a in range(c[i])], dtype=object).reshape(shape)

    # In a cell k_i<c_i is fixed, while k_i=c_i permits n_i=c_i+u_i.
    # Every chain is weighted using Theorem 4.9 after flag inversion.
    # Between recorded ranks at distance d the available ascent positions
    # form a path of length d-1, reduced to max(0,d-2) in the final gap.
    A = {}
    for k in box:
        p = R[k]
        shape = tuple(c[i] if k[i]==c[i] else 1 for i in I)
        if p == 0:
            A[k] = np.ones(shape+(1,), dtype=object)
            continue
        B = [np.zeros(shape+(j//2+1,), dtype=object) for j in range(p)]
        for h in product(*(range(ki+1) for ki in k)):
            if h == k or any(k[i]>h[i] for i in blocked[h]):
                continue
            j = R[h]
            assert j < p
            P = A[h]
            m = 1
            for i in I:
                if k[i] < c[i]:
                    m *= comb(k[i],h[i])
                elif h[i] < c[i]:
                    P = P * W[i,h[i]]
            B[j] += P if m == 1 else m*P
        F = np.zeros(shape+(p//2+1,), dtype=object)
        G = np.zeros(shape+((p-1)//2+1,), dtype=object)
        for j,P in enumerate(B):
            d = p-j
            for target, n in ((F,d),(G,d-1)):
                for e in range(n//2+1):
                    coeff = (-1)**(d-1+e)*comb(n-e,e)
                    target[..., e:e+j//2+1] += coeff*P
        A[k] = F
        base = tuple(map(int,G[(0,)*4]))
        assert base[0]>0 and base[-1]>0, (v,k,base)
        cells[p][v] += 1
        for a in np.ndindex(shape):
            row = tuple(map(int,G[a]))
            if any(row):
                rows[p].add(row)
        if k == c:
            u = (3,5,1,1)  # Relative to c: the original adjacent (1,2), t=2.
            ev = [0]*G.shape[-1]
            for a in np.ndindex(shape):
                m = 1
                for i in I:
                    m *= comb(u[i],a[i])
                for e,b in enumerate(G[a]):
                    ev[e] += m*int(b)
            assert tuple(ev) == checkpoints[v]
    print("verified independent checkpoint", v, "cells including rank zero", len(box),
          flush=True)

def certificate(rs):
    d = len(next(iter(rs)))-1
    endpoints = (min(g[0] for g in rs), min(g[-1] for g in rs))
    if min(endpoints)<0 or d<2:
        return endpoints, []
    for resolution in (1,8,64):
        found = []
        for exponent in range(-23,13):
            for m in range(resolution,2*resolution):
                u = Fraction(m,resolution)*Fraction(2)**exponent
                sign = (-1)**(len(found)+1)
                w = [sign*(-u.numerator)**e*u.denominator**(d-e)
                     for e in range(d+1)]
                low = None
                for g in rs:
                    a = sum(x*y for x,y in zip(g,w))
                    if a <= 0:
                        break
                    if low is None or a < low:
                        low = a
                else:
                    found.append((str(-u),low))
                    if len(found)==d-1:
                        return endpoints,found
    return endpoints,None

for v in checkpoints:
    compute(v)
for p,rs in sorted(rows.items()):
    print("rank",p,"cells",tuple(cells[p][v] for v in checkpoints),
          "distinct nonzero Newton rows",len(rs),
          "endpoint minima and strict cut minima",certificate(rs),flush=True)
```
