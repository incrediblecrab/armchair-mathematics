```python
import math, itertools
from fractions import Fraction as Q
from functools import lru_cache
from collections import Counter
import sympy as sp

p = sp.Symbol("p")
C = math.comb

@lru_cache(None)
def roots(co):
    if not any(co):
        return None
    h = sp.Poly.from_list(list(reversed(co)), gens=p)
    ans = []
    for (a,b), _ in h.intervals(eps=sp.Rational(1,2**36)):
        a,b = Q(a),Q(b)
        if 0 < a <= b < 1:
            ans.append((a,b))
        else:
            assert b <= 0 or a >= 1
    return tuple(ans)

def profiles(n,d):
    # H(0), H(1), H'(0), H'(1), 16 H(1/2) specify a quartic.
    # The last is integral: the Boolean table has integral multilinear
    # coefficients in the {0,1} basis, and has degree at most four.
    for a,b,u0,v0,q in itertools.product(range(2),range(2),range(n+1),
                                          range(n+1),range(17)):
        u,v = (1-2*a)*u0,(2*b-1)*v0
        B = b-a-u
        V = v-u-2*B
        z = q-16*a-8*u-4*B+2*V
        y = V-2*z
        h = (a,u,B-y-z,y,z)
        if any(h[d+1:]): continue
        layers = tuple(sum(h[i]*C(n-i,k-i) for i in range(min(k,4)+1))
                       for k in range(n+1))
        if all(0<=N<=C(n,k) for k,N in enumerate(layers)):
            yield h,layers

def greedy(n,j,ls,table=False):
    # j coordinates have positive sign in the oriented derivative sum.
    # For fixed layer size and output count, choose the rows with largest
    # number of positive coordinates equal to 1. This ordering is independent
    # of p, and simultaneously optimizes the objective at every interior p.
    moment = []
    for k,N in enumerate(ls):
        val = 0
        for t in range(min(j,k),max(0,k-n+j)-1,-1):
            take = min(N,C(j,t)*C(n-j,k-t))
            val += take*(2*t-k)
            N -= take
        assert N==0
        moment.append(val)
    bern = [moment[k+1]+moment[k]-(2*j-n)*ls[k] for k in range(n)]
    return tuple(sum(bern[k]*(-1)**(s-k)*C(n-1-k,s-k) for k in range(s+1))
                 for s in range(n))

def horner_iv(co,a,b):
    # p is nonnegative throughout the isolating interval.
    l = h = Q(0)
    for c in reversed(co):
        l,h = c+min(a*l,b*l),c+max(a*h,b*h)
    return l,h

def construct(n,j,ls):
    v=0
    for k,N in enumerate(ls):
        xs=sorted((x for x in range(1<<n) if x.bit_count()==k),
                  key=lambda x:-(x&((1<<j)-1)).bit_count())
        for x in xs[:N]:
            v |= 1<<x
    mob=[(v>>x)&1 for x in range(1<<n)]
    for i in range(n):
        for x in range(1<<n):
            if (x>>i)&1: mob[x]-=mob[x^(1<<i)]
    return hex(v),max((x.bit_count() for x,z in enumerate(mob) if z),default=0)

for n,d in ((4,3),(5,4),(6,4),(7,4),(8,4),(9,4),(10,4)):
    stats=Counter()
    best=(Q(0),None)
    first=[]
    for h,ls in profiles(n,d):
        hs=list(h); hs[1]-=1
        rs=roots(tuple(hs))
        if rs==(): continue
        stats['bias profiles with interior fixed point']+=1
        for j in range(n+1):
            co=greedy(n,j,ls)
            if rs is None:
                der=tuple(i*co[i] for i in range(1,len(co)))
                crit=roots(der) if any(der) else ()
                intervals=((Q(0),Q(0)),(Q(1),Q(1)))+crit
            else:
                intervals=rs
            for a,b in intervals:
                stats['evaluations']+=1
                lo,hi=horner_iv(co,a,b)
                if hi>best[0]:
                    best=(hi,(h,ls,j,str(a),str(b),co))
                if hi>0 and hi**2>d:
                    if lo<=0 or lo**2<=d:
                        stats['straddle']+=1
                        continue
                    stats['relaxed strict hits']+=1
                    if 0<a<=b<1:
                        tab,actual=construct(n,j,ls)
                        stats['greedy true degree '+str(actual)]+=1
                        if actual<=d or len(first)<1:
                            if len(first)<3: first.append((h,j,str(a),str(b),float(lo),actual,tab))
    print("n,d =",n,d,stats,flush=True)
    print("upper =", float(best[0]),str(best[0]),"at",best[1],"excludes:",best[0]**2<=d,flush=True)
    print("first strict hits:",first,flush=True)
```
