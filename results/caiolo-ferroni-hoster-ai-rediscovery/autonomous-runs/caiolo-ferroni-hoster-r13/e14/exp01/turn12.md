```python
from math import comb, gcd, lcm
from fractions import Fraction as F
from functools import reduce
from itertools import product
import sympy as sp

x = sp.Symbol("x")

def profile(d):
    # Inclusion-exclusion over free cuts. Between successive free cuts,
    # v extra stable ascent marks can be inserted in C(ell+1-v,v) ways.
    r, h = len(d), (len(d)-1)//2
    dp = {0: [F(1)] + [F(0)]*h}
    for j in [*range(1,r-1),r]:
        c = [F(0)]*(h+1)
        for k,old in dp.items():
            if k and j-k < 2:
                continue
            mass, prob = d[k], F(1)
            for a in d[k+1:j]:
                mass += a
                prob *= F(a,mass)
            ell = max(0,j-k-2-int(k!=0))
            cut = int(j<r)
            for v in range((ell+1)//2+1):
                u = (-1)**v * prob * comb(ell+1-v,v)
                for i in range(h+1-cut-v):
                    c[i+cut+v] += old[i]*u
        dp[j] = c
    den = lcm(*(v.denominator for v in c))
    c = [int(v*den) for v in c]
    g = reduce(gcd,c)
    return [v//g for v in c]

def sturm(c,t):
    p = sp.Poly.from_list([(-1)**i*c[i] for i in range(len(c)-1,-1,-1)],x)
    sf = p.sqf_part()
    seq = sf.sturm()
    def V(y):
        vals = [g.LC() if y==sp.oo else g.eval(y) for g in seq]
        signs = [v>0 for v in vals if v]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    assert p.eval(t)!=0
    return sf.degree(),tuple(V(y) for y in (0,t,sp.oo))

def diagnostic_pencil(d1,d2,t):
    a,b = profile(d1),profile(d2)
    h = len(a)-1
    # (1-u)A/A(0) + u B/B(0); positive scalar clearing is harmless.
    def trial(u):
        s,v = (u.denominator-u.numerator)*b[0],u.numerator*a[0]
        c = [s*i+v*j for i,j in zip(a,b)]
        g = reduce(gcd,c)
        c = [i//g for i in c]
        return c,sturm(c,t)
    lo,hi = F(0),F(1)
    _,(_,va) = trial(lo)
    _,(_,vb) = trial(hi)
    below = va[0]-va[1]
    assert vb[0]-vb[1]==below+2 and va[0]-va[2]==vb[0]-vb[2]==h
    for _ in range(100):
        u=(lo+hi)/2
        c,(sd,v)=trial(u)
        if v[0]-v[2]<sd:
            print("diagnostic positive mixture, NOT a matroid:", "rank",len(d1),
                  "u",u,"primitive ascending coefficients",c,
                  "square-free degree",sd,"Sturm at 0,t,infinity",v,flush=True)
            return
        if v[0]-v[1]==below: lo=u
        else: hi=u
    raise ArithmeticError("failed to isolate a nonreal mixture")

diagnostic_pencil((1,1,1,2,3,2,158),(4,1,1,2,1,1,2),sp.Rational(1,21))
def doubles(P):
    return [1+int(j in P) for j in range(1,20)]+[2]
diagnostic_pencil(doubles((2,7,12,17)),doubles((3,5,14,16)),sp.Rational(31,16))

# Realize both rank-20 profiles in a SIMPLE, CONNECTED dual on 25 elements.
# N=T_5(U_1,1 + U_1,2^4 + U_1,16); deleting its singleton class first
# leaves 5 rank-one classes, from which the four doubles finish the pairs.
# More generally vary s, truncating N* to rank 20. Orbit keys (a,f,b,j)
# record singleton-class occupancy, #full pairs, #half pairs, large occupancy.
def whole(r,s):
    def rank(v):
        a,f,b,j=v
        return min(r,a+2*f+b+j-5+min(5,6-a-f-int(j==s)))
    top=(1,4,0,s)
    def covers(v):
        a,f,b,j=v
        if not a: yield 1,f,b,j
        if f+b<4: yield a,f,b+1,j
        if b: yield a,f+1,b-1,j
        if j<s: yield a,f,b,j+1
    flats=sorted((v for a in (0,1) for f in range(5) for b in range(5-f)
                  for j in range(s+1) for v in [(a,f,b,j)]
                  if all(rank(w)>rank(v) for w in covers(v))),key=rank)
    assert flats[-1]==top
    # Inverse of D(v,w)=(-1)^gap [gap+1]_x; H*=D^{-1}A,
    # A(v,w)=(-x)^gap. At the final flat the last power cancels.
    Faug={}
    for w in flats:
        a,f,b,j=w
        rw=rank(w)
        if not rw:
            Faug[w]=(1,)
            continue
        width=rw+1-int(w==top)
        delta=[0]*(width+1)
        for v,P in Faug.items():
            aa,ff,bb,jj=v
            if aa>a or ff>f or jj>j: continue
            mult=0
            for z in range(max(0,bb-b),min(bb,f-ff)+1):
                mult+=comb(f,ff)*comb(f-ff,z)*2**z*comb(b,bb-z)
            if not mult: continue
            g=rw-rank(v)
            assert g>0
            scale=mult*comb(j,jj)*(-1)**(g+1)
            for i,y in enumerate(P):
                delta[i]+=scale*y
                delta[i+g+1-int(w==top)]-=scale*y
        assert sum(delta)==0
        for i in range(1,width):
            delta[i]+=delta[i-1]
        Faug[w]=tuple(delta[:-1])
    c=Faug[top]
    assert c==c[::-1]
    p=sp.Poly.from_list(c[::-1],x)
    sf=p.sqf_part()
    neg=sf.count_roots(-sp.oo,0)
    print("connected laminar actual matroid",r,"s",s,"flat orbits",len(flats),
          "H* through middle",c[:(r+1)//2],"sf degree",sf.degree(),
          "negative roots",neg,flush=True)

for s in (16,20,32):
    whole(20,s)
```
