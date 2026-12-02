```python
from functools import cache
from itertools import product
from math import comb
from collections import defaultdict
import sympy as sp
from sympy.polys.rings import ring

R, q, t = ring("q,t", sp.ZZ)
one, zero = R.one, R.zero

@cache
def gaussian(n, k, v):
    if k == 0 or k == n:
        return one
    return gaussian(n-1, k-1, v) + v**k * gaussian(n-1, k, v)

def gamma(a, b, r, delete):
    top = (1, a, b)
    types = sorted((u for u in product(range(2), range(a+1), range(b+1))
                    if sum(u) < r and not (delete and u == (1,0,0))), key=sum)
    types.append(top)
    # F is the bottom row of A^{-1}, using subflat multiplicities per upper flat.
    F = {}
    for v in types:
        e, h, k = v
        rank = r if v == top else sum(v)
        f = [zero]*(rank+1)
        if rank == 0:
            f[0] = one
        if v == top:
            hstar = [zero]*(rank+1)
        for (l,i,j), fu in F.items():
            if l > e or i > h or j > k:
                continue
            d = rank-l-i-j
            z = (gaussian(h,i,q)*gaussian(k,j,t)
                 *q**((e-l)*i)*t**((e-l)*j))
            signed = (-1)**d * z
            for n, c in enumerate(fu):
                w = c*signed
                for s in range(d+1):
                    f[n+s] -= w
                if v == top:
                    hstar[n+d] += w
        F[v] = f
    H = [c+h for c,h in zip(F[top],hstar)]
    assert H[-1] == zero and H[:-1] == H[-2::-1]
    residual = H[:-1]
    G = []
    for i in range((r-1)//2+1):
        c = residual[i]
        G.append(c)
        for j in range(r-2*i):
            residual[i+j] -= c*comb(r-1-2*i,j)
    assert not any(residual)
    return G

def disc(g):
    if len(g) == 3:
        a,b,c = g
        return b*b-4*a*c
    d,c,b,a = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def ev(p, Q, T):
    return sum(int(c)*Q**i*T**j for (i,j),c in p.items())

X = sp.Symbol("X")
def sturm_slice(D, diagonal):
    co = defaultdict(int)
    for (i,j), c in D.items():
        if diagonal:
            co[i+2*j] += int(c)
        else:
            co[j] += int(c)*2**i
    co = {i:c for i,c in co.items() if c}
    v = min(co)
    p = sp.Poly.from_dict({(i-v,):c for i,c in co.items()}, X, domain=sp.ZZ)
    # Strip positive content at each step; correct the sign of pseudo-division.
    s = [p.primitive()[1], p.diff().primitive()[1]]
    while not s[-1].is_zero:
        a,b = s[-2:]
        rem = a.prem(b)
        if rem.is_zero:
            break
        sign = -1 if b.LC() < 0 and (a.degree()-b.degree()+1)%2 else 1
        s.append((-sign*rem).primitive()[1])
    def changes(seq):
        signs = [sp.sign(c) for c in seq if c]
        return sum(x != y for x,y in zip(signs,signs[1:]))
    print("Sturm:", "t=q^2" if diagonal else "q=2", "removed power",v,
          "residual degree",p.degree(),"sign at 2",sp.sign(p.eval(2)),
          "variations at 2,+inf", changes([f.eval(2) for f in s]),
          changes([f.LC() for f in s]), flush=True)

def shifted_stats(p):
    # Coefficients in the nonnegative parameters u=q-2, v=t-2.
    mid, out = defaultdict(int), defaultdict(int)
    for (i,j), c in p.items():
        for k in range(i+1):
            mid[k,j] += int(c)*comb(i,k)*2**(i-k)
    for (k,j), c in mid.items():
        for l in range(j+1):
            out[k,l] += c*comb(j,l)*2**(j-l)
    return (out[0,0],sum(c>0 for c in out.values()),sum(c<0 for c in out.values()))

fields = [2,3,4,5,7,8,9,11,13,16,25,32,49,64,81,125,256,1024,65536]
for a,b,r in [(5,1,7),(3,3,7),(4,2,7),(5,1,6),(3,3,6),(4,2,6),
              (4,1,6),(3,2,6)]:
    for delete in (False,True):
        G = gamma(a,b,r,delete)
        D = disc(G)
        print("PG dimensions, rank, delete:",(a,b,r,delete),flush=True)
        if (a,b,r) == (5,1,7):
            sturm_slice(D,True)
        if (a,b,r) == (3,3,7):
            sturm_slice(D,False)
        if (a,b,r) in [(5,1,7),(3,3,7)]:
            print("at (2,4): G ascending =", [ev(g,2,4) for g in G],
                  "disc =",ev(D,2,4),flush=True)
        c,npos,nneg = shifted_stats(D)
        print("disc(2+u,2+v): constant, #positive, #negative =",c,npos,nneg,flush=True)
        if nneg or c <= 0:
            for Q in fields:
                targets = fields if b != 1 else sorted(set(fields + list(range(2,65)) +
                          [max(2,Q**k+i) for k in (1,2,3,4) for i in (-2,-1,0,1,2)]))
                for T in targets:
                    g = [ev(f,Q,T) for f in G]
                    if g[-1] and disc(g) < 0:
                        print("COUNTEREXAMPLE:",a,b,r,delete,Q,T,g,disc(g),flush=True)
                        raise SystemExit
            print("grid: no negative discriminant",flush=True)
```
