```python
from math import comb
from functools import lru_cache
from collections import Counter, defaultdict

@lru_cache(None)
def C(n, j):
    return comb(n, j) if 0 <= j <= n else 0

@lru_cache(maxsize=60000)
def table(m, t, S, D, ell, n):
    if not (0 <= ell <= 2 and 0 <= S <= m+3 and 0 <= D <= 3):
        return ()
    out = Counter()
    for j in range(4-ell):
        A = C(m, S-j)*sum(C(3-j,l)*C(j,D-l)*C(m-S+j+l,t)
                           for l in range(4-j))
        if not A:
            continue
        for p in range(ell, 4-j):
            w = A*C(3-ell,j)*C(3-ell-j,p-ell)
            for i in range(n-j-p+1):
                out[i+j,p] += w*C(n-j-p,i)
    return tuple((g,p,w) for (g,p),w in out.items() if w)

# Independent Ptolemy expansion of F itself (no z or layer normalization).
a,b,c,d,e,f = steps = tuple(256**i for i in range(6))
origin = 96*sum(steps)
def shift(poly, a):
    return [x+a for x in poly]
p03 = shift([0,a+b],-c)
p02 = shift([0]+p03,-b)
p24 = shift([0,c],-b)
p05 = shift([a,e],-d)
p35 = shift(p03+p05,-a)
p26 = shift(shift(p02,d)+shift(p24,e),-a)
p27 = shift(p02+shift(p26,f),-e)
p28 = shift(p02+p27,-f)
p57 = shift(p05+[f],-e)

def mul(P, fac):
    out = {}
    for y in fac:
        for x,w in P.items():
            z = x+y
            out[z] = out.get(z,0)+w
    return out

base = {origin:1}
for m in range(1,31):
    base = mul(base,p35)
    if m not in (24,30):
        continue
    for r,v in ((1,2),(3,0)):
        k = 2
        full = base
        for fac in [p27]*r+[p28]*v+[p57]*k:
            full = mul(full,fac)
        for key, coeff in full.items():
            ae,be,q,w,ee,fe = [(key//z)%256-96 for z in steps]
            h = r+k-fe
            t = be+3
            s = t-w-m-ae
            ell = ee+r+v+k-s
            N = 3-w
            S = N-h
            D = S-m-q
            n = min(N,3)
            assert N >= 0 and 0 <= ell <= v
            expect = C(v,ell)*sum(z*C(N-n,s-g)*C(k,h-p)
                                  for g,p,z in table(m,t,S,D,ell,n))
            assert coeff == expect, (r,v,m,k,key,coeff,expect)
        assert sum(full.values()) == 4**m*8**r*11**v*3**k
        print("Ptolemy cross-check (r,v,m,k), all nonzero coefficients:",
              (r,v,m,k),len(full),flush=True)

# Try a simpler uniform sign certificate for 14 and 07, including the
# bottom layers. Pair the common binomial kernels (1+X)^(N-n)(1+Y)^k.
# Conditioning each pair of subsets on its intersection and union leaves
# binomial weights nonincreasing with absolute distance from the midpoint.
# Record failures of the sufficient rectangular-prefix test, at factors 1,3.
def bounds(M,L,R,dh):
    groups = defaultdict(lambda: defaultdict(lambda: [0,0]))
    for i,A,B,delta in ((0,M,M,0),(1,L,R,dh)):
        for g,p,z in A:
            for G,P,Z in B:
                groups[g+G,p+P][abs(G-g),abs(P-p+2*delta)][i] += z*Z
    guarantees = [True,True]
    for cells in groups.values():
        xs = sorted({x for x,y in cells})
        ys = sorted({y for x,y in cells})
        lc,rc = [0]*len(ys),[0]*len(ys)
        for x in xs:
            l,r = 0,0
            for i,y in enumerate(ys):
                ll,rr = cells.get((x,y),(0,0))
                l += ll
                r += rr
                lc[i] += l
                rc[i] += r
                if lc[i] < rc[i]:
                    return False,False
                if lc[i] < 3*rc[i]:
                    guarantees[1] = False
    return tuple(guarantees)

for m in (24,30):
    for ell in (0,1,2):
        for direct in ("14","07"):
            count = Counter()
            first = None
            for n in range(4):
                for S in range((m+3 if n==3 else n)+1):
                    for D in (1,2):
                        for t in range(m+4):
                            M = table(m,t,S,D,ell,n)
                            if direct=="14":
                                L = table(m,t,S,D+1,ell,n)
                                R = table(m,t,S,D-1,ell,n)
                                dh = 0
                            else:
                                L = table(m,t,S+1,D+1,ell,n)
                                R = table(m,t,S-1,D-1,ell,n)
                                dh = -1
                            if not L or not R:
                                continue
                            good,strong = bounds(M,L,R,dh)
                            count["classes"] += 1
                            count["factor1_inconclusive"] += not good
                            count["factor3_inconclusive"] += not strong
                            if not good and first is None:
                                first = (n,S,D,t)
            print("uniform prefix test",m,ell,direct,dict(count),
                  "first inconclusive at factor 1:",first,flush=True)
```
