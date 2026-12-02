```python
from itertools import combinations_with_replacement
from functools import reduce
from fractions import Fraction
from math import comb, gcd
from time import monotonic

def C(n, j):
    return comb(n, j) if 0 <= j <= n else 0

def lin(terms, length):
    out = [0]*length
    for w, p in terms:
        if w:
            for j, v in enumerate(p):
                out[j] += w*v
    return tuple(out)

def band(p, d):
    prefix = [0]
    for v in p:
        prefix.append(prefix[-1]+v)
    return tuple(prefix[min(len(p),j+1)]-prefix[max(0,j-d)]
                 for j in range(len(p)+d))

def family(r, c):
    h = r-1
    d = h//2
    sign = lambda a: (-1 if a%2 else 1)

    def gamma(p):
        assert len(p)==h+1 and p==p[::-1]
        g = []
        for j in range(d+1):
            g.append(p[j]-sum(v*C(h-2*i,j-i) for i,v in enumerate(g)))
        return tuple(g)

    # B[s] = F* for the Boolean interval of rank s (Proposition 4.6).
    B = [(1,)]
    for s in range(1,h+1):
        B.append(lin(((sign(s-j+1)*C(s,j),band(B[j],s-j))
                      for j in range(s)), s+1))

    # U[u,e] = coefficient of binom(n-c,e) in F* of U_{c,n} plus u coloops.
    U = {}
    for u in range(h-c+1):
        s = c+u
        low = [band(B[z],s-z) for z in range(s)]
        for e in range(c):
            terms = []
            for z in range(e,s):
                w = sum(C(c,j-e)*C(u,z-j) for j in range(max(e,z-u),min(c,z+1)))
                if w:
                    terms.append((sign(s-z+1)*w,low[z]))
            terms.extend((sign(u-v+1)*C(u,v),band(U[v,e],u-v)) for v in range(u))
            U[u,e] = lin(terms,s+1)

    # If W_s(I) sums F*_[0,F] over rank-s flats of the uncoupled
    # direct sum on block set I, the desired H* is
    # sum_s (-1)^(h-s) [h-s+1]_x (W_s(1234) - sum_exceptional W_s(ij)).
    # The subtraction at s=h deletes old hyperplanes. At s<h it inserts
    # F* for each new rank-h hyperplane by Proposition 4.6.
    weights = [tuple(sign(h-s)*v for v in gamma(band(B[s],h-s))) for s in range(h+1)]
    full = {(u,e):tuple(sign(h-c-u)*v for v in gamma(band(p,h-c-u)))
            for (u,e),p in U.items()}

    def uncoupled(b):
        # Start with Boolean restrictions; remove each cap violation, then
        # insert the full-block restriction. Two violations cannot fit in h.
        base = [lin(((C(b*c,s-E),weights[s]) for s in range(E,h+1)),d+1)
                for E in range(h+1)]
        adjust = {}
        for e in range(c):
            for other in range(h-c+1):
                terms = []
                for s in range(c+other,h+1):
                    removed = sum(C(c,j-e)*C((b-1)*c,s-j-other)
                                  for j in range(c,min(c+e,s-other)+1))
                    terms.append((-removed,weights[s]))
                    terms.append((C((b-1)*c,s-c-other),full[s-c,e]))
                adjust[e,other] = lin(terms,d+1)
        def row(es):
            E = sum(es)
            return lin([(1,base[E])]+[(1,adjust[e,E-e]) for e in es if E-e<=h-c],d+1)
        return row

    two,four = uncoupled(2),uncoupled(4)
    pairrows = {(a,b):two((a,b)) for a,b in combinations_with_replacement(range(c),2)
                if a+b<=h}
    primitive = set()
    for es in combinations_with_replacement(range(c),4):
        if sum(es)>h:
            continue
        p = four(es)
        support = sum(v!=0 for v in es)
        # For support 0,1,2,>=3 the number of exceptional pairs containing
        # the support is 5, either 2 or 3, either 0 or 1, or 0, respectively.
        mult = ((5,), (2,3), (0,1), (0,), (0,))[support]
        for m in mult:
            q = tuple(a-m*b for a,b in zip(p,pairrows[es[-2:]])) if m else p
            if support==0:
                base = q
            if any(q):
                assert q[0]>0 and q[-1]>0
                g = reduce(gcd,q)
                primitive.add(tuple(v//g for v in q))
    return base, primitive

def run(r,c):
    start = monotonic()
    base,rows = family(r,c)
    checks = {6:((457,15581,30162),14),7:((4970,356292,1627364,472582),21),
              8:((6430,1008810,9567642,9688556),27)}
    if r in checks:
        assert (base,len(rows))==checks[r]
    d = len(base)-1
    for resolution in (2,8,32):
        nodes = []
        for k in range(-2*r,r+1):
            for j in range(resolution,2*resolution):
                y = Fraction(j,resolution)*Fraction(2)**k
                sg = (-1)**(len(nodes)+1)
                p,q = -y.numerator,y.denominator
                weights = [sg*p**i*q**(d-i) for i in range(d+1)]
                if sum(a*b for a,b in zip(base,weights))<=0:
                    continue
                if all(sum(a*b for a,b in zip(row,weights))>=0 for row in rows):
                    nodes.append(-y)
                    if len(nodes)==d-1:
                        print("CERTIFIED",r,c,"primitive rows",len(rows),"separators",
                              ",".join(map(str,nodes)),"seconds",round(monotonic()-start,1),
                              flush=True)
                        return
        print("resolution",resolution,"found",len(nodes),"of",d-1,flush=True)
    print("INCONCLUSIVE",r,c,flush=True)

start = monotonic()
for r,c in [(6,3),(7,4),(8,4)]+[(2*k,k) for k in range(11,21)]+[(48,24),(56,28),(64,32)]:
    if monotonic()-start>145:
        break
    run(r,c)
```
