```python
# Search frame matroids of gain-expanded complete multipartite graphs.
# These have the complex representation e_i and e_i-zeta^k e_j for
# adjacent vertices i,j and 0<=k<q. Flats are specified by zero coordinates
# and connected nonzero blocks with relative phases. Contraction again gives
# a multipartite graph: any block meeting two colors is universal.
import math, time
from functools import lru_cache as memo
from itertools import product
from collections import Counter
import numpy as np
from fractions import Fraction

@memo(None)
def fib(d):
    return [(-1)**i*math.comb(d-i,i) for i in range(d//2+1)]
@memo(None)
def stir(n,k):
    if k==0 or k>n:return int(n==k)
    return stir(n-1,k-1)+k*stir(n-1,k)
def sign(p,t):
    v=p[-1];a,b=t.as_integer_ratio();s=1
    for x in reversed(p[:-1]):
        s*=b;v=v*a+x*s
    return (v>0)-(v<0)
def certify(p):
    if len(p)<3:return True
    if len(p)==3:return p[1]**2>=4*p[0]*p[2]
    s=Fraction(p[0]*(len(p)-1),p[1])
    lg=[math.log(c)+i*(math.log(s.numerator)-math.log(s.denominator)) for i,c in enumerate(p)]
    z=sorted(np.roots([math.exp(v-max(lg)) for v in reversed(lg)]),key=lambda a:a.real)
    ts=[s*Fraction(float((a.real+b.real)/2)) for a,b in zip(z,z[1:])]
    if all(t<0 for t in ts) and all(a<b for a,b in zip(ts,ts[1:])) and all(sign(p,t)==(-1)**(len(p)-2-i) for i,t in enumerate(ts)):return True
    import sympy as sp
    P=sp.Poly.from_list(list(reversed(p)),sp.Symbol('t'))
    return sum(m for _,m in P.intervals())==P.degree()
def run(q,end):
    @memo(None)
    def dow(n):
        if not n:return (1,)
        a=dow(n-1)
        return tuple(v+(1+q*j)*w for j,(v,w) in enumerate(zip((0,)+a,a+(0,))))
    @memo(None)
    def mixed(rem,s):
        # Inclusion-exclude forbidden nonzero blocks supported on one color.
        n=sum(rem)+s
        a=Counter({(0,0):1})
        for v in rem:
            b=Counter()
            for (i,j),w in a.items():
                for x in range(v+1):
                    for y in range(x+1):
                        z=stir(x,y)
                        if z:b[i+x,j+y]+=w*math.comb(v,x)*(-1)**y*q**(x-y)*z
            a=b
        p=[0]*(n+1)
        for (i,j),v in a.items():
            for l,w in enumerate(dow(n-i)):p[j+l]+=v*w
        return p
    @memo(None)
    def h(parts,s):
        r=s+sum(parts)
        if r<=1:return (1,)
        out=[0]*((r-1)//2+1)
        for t in product(*(range(v+1) for v in parts)):
            ways=math.prod(math.comb(v,y) for v,y in zip(parts,t))
            rest=tuple(sorted(v-y for v,y in zip(parts,t) if v>y))
            for m,c in enumerate(mixed(rest,s)):
                if not c:continue
                k=m+sum(t);d=r-k
                if not d:continue
                u=h(tuple(sorted(v for v in t if v>1)),m+t.count(1)) if k else (1,)
                n=ways*c*(-1)**(d+1)
                for j,y in enumerate(fib(d if k else d-1)):
                    for i,x in enumerate(u):out[i+j]+=n*y*x
        return tuple(out)
    assert h((),3)[0]==(1+q)*(1+2*q)
    cases=[((a,b),s) for a in range(2,7) for b in range(a,16) for s in (0,1,3,7)]
    cases += [((a,b,c),s) for a in range(2,5) for b in range(a,6) for c in range(b,8) for s in (0,2,4)]
    n=0
    for parts,s in cases:
        p=h(parts,s)
        if not certify(p):
            print("FOUND: field-root order, part sizes, universal vertices, gamma",q,parts,s,p,flush=True)
            return False
        n+=1
        if time.monotonic()>end:break
    print(q,n,"exactly certified",flush=True)
    return True
end=time.monotonic()+235
for q in (2,101,10**5,5,1):
    if not run(q,min(end,time.monotonic()+44)) or time.monotonic()>end:break
```

