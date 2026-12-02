```python
from math import gcd, lcm
from sympy import QQ, Poly, Rational, symbols
from sympy.polys.rings import ring

R, u, v = ring("u,v", QQ)
z = symbols("z")

def extensions(N, cap, a, b):
    if cap is not None and b == cap:
        return R.one
    w = R.one
    for j in range(b-a):
        w = w * (N-a-j) * QQ(1, j+1)
    return w

def gamma(family):
    if family == "4+4":
        N, M, c, d = u+5, v+5, 4, 4
    else:
        N, M, c, d = u+7, v+2, 6, None
    # In the free block the target is just a subset of size b, even if b=M.
    # At small integer M all unreachable states have zero incoming flag count.
    ranks = [[(i,k-i) for i in range(min(c,k)+1)
              if d is None or k-i <= d] for k in range(7)]
    edges = {(a,b): extensions(N,c,a[0],b[0])*extensions(M,d,a[1],b[1])
             for j in range(7) for k in range(j+1,7)
             for a in ranks[j] for b in ranks[k]
             if a[0] <= b[0] and a[1] <= b[1]}
    states = [{(0,0):R.one}]
    f = [R.one]
    for mask in range(1,64):
        k = mask.bit_length()
        prev = states[mask ^ (1 << (k-1))]
        curr = {b:sum((w*edges[a,b] for a,w in prev.items() if (a,b) in edges),
                      R.zero) for b in ranks[k]}
        states.append(curr)
        f.append(sum(curr.values(), R.zero))
    beta = f[:]
    for bit in (1,2,4,8,16,32):
        for mask in range(64):
            if mask & bit:
                beta[mask] = beta[mask] - beta[mask ^ bit]
    return [sum((beta[63 ^ S] for S in range(32)
                 if not (S & (S << 1)) and S.bit_count() == j), R.zero)
            for j in range(4)]

def disc(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def at(P,i,j):
    return sum(k*i**a*j**b for (a,b),k in P.items())

def stats(P):
    return (len(P), sum(k<0 for k in P.values()), str(min(P.values())),
            str(P.get((0,0),0)))

for family in ("4+4","6+free"):
    g = gamma(family)
    L = lcm(*(int(k.denominator) for P in g for k in P.values()))
    G = [L*P for P in g]
    D = disc(G)
    print("\nFamily:", family, "common denominator:", L)
    print("gamma at lower corner:", [str(P.get((0,0),0)) for P in g])
    print("stats = (#nonzero, #negative, smallest nonzero coefficient, constant)")
    print("scaled gamma stats:", [stats(P) for P in G])
    print("scaled discriminant stats:", stats(D), flush=True)
    # Try a shorter certificate: two fixed rational sign separators for every
    # parameter pair. Certify the signs coefficientwise on the shifted quadrant.
    rat = sorted({(p,q) for p in range(1,33) for q in range(1,65) if gcd(p,q)==1},
                 key=lambda t:(sum(t),t))
    def sep(p,q):
        return sum(((-p)**j*q**(3-j)*G[j] for j in range(4)),R.zero)
    neg = pos = None
    for p,q in rat:
        P = sep(p,q)
        if max(P.values()) <= 0 and P.get((0,0),0) < 0:
            neg = p,q
            break
    if neg:
        for p,q in rat:
            if p*neg[1] <= neg[0]*q:
                continue
            P = sep(p,q)
            if min(P.values()) >= 0 and P.get((0,0),0) > 0:
                pos = p,q
                break
    print("negative then positive separators for gamma(-p/q):", neg,pos)
    for t in (neg,pos):
        if t:
            P = sep(*t)
            print("separator",t,"stats for sign-corrected polynomial:",
                  stats(P if t==pos else -P))
    if min(D.values()) < 0 or D.get((0,0),0) <= 0:
        # Exact root isolation in the remaining parameter on unbounded slices.
        for fixed in (0,1,2,3,5,10,25,100,1000):
            coeff = {}
            for (i,j),k in D.items():
                e,val = (j,k*fixed**i) if family=="4+4" else (i,k*fixed**j)
                coeff[e,] = coeff.get((e,),0) + int(val)
            P = Poly.from_dict(coeff,z)
            iso = P.intervals(inf=0,eps=Rational(1,100))
            cuts = {0}
            for (lo,hi),mult in iso:
                cuts.update(max(0,int(lo)+d) for d in (-1,0,1,2))
                cuts.add(int(hi)+1)
            bad = [i for i in sorted(cuts) if P.eval(i)<0]
            print("fixed shifted parameter:",fixed,"nonnegative root isolators:",iso,
                  "negative integer witnesses:",bad,flush=True)
            if bad:
                i,j = (fixed,bad[0]) if family=="4+4" else (bad[0],fixed)
                values = [at(Q,i,j) for Q in g]
                print("WITNESS shifted params:",i,j,"gamma:",list(map(str,values)),
                      "discriminant:",str(disc(values)),flush=True)
                break
```
