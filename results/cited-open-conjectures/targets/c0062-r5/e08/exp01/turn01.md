```python
from tempfile import NamedTemporaryFile
src = r'''
from collections import Counter
from functools import cache
from itertools import product
from math import gcd
from sympy import ZZ, divisors, cyclotomic_poly, Symbol, Poly
from sympy.polys.rings import ring

R,t,u,v = ring("t,u,v", ZZ)
X = Symbol("X")
@cache
def fac(f):
    a,b,c,h = f
    z = t**a*u**b*v**c
    if h == 1: return 1-z
    return sum(int(y)*z**i[0] for i,y in Poly(cyclotomic_poly(h,X),X).terms())
def mulfac(p,counts):
    for f,h in counts.items():
        p *= fac(f)**h
    return p
def red(p,D):
    if not p: return R.zero,Counter()
    E = D.copy()
    for f,h in D.items():
        for _ in range(h):
            q,r = p.div(fac(f))
            if r: break
            p=q
            E[f]-=1
    return p,+E
def add(terms):
    if not terms: return R.zero,Counter()
    D=Counter()
    for p,E in terms: D |= E
    return red(sum((mulfac(p,D-E) for p,E in terms),R.zero),D)
def times(A,B):
    p,D=A; q,E=B
    return red(p*q,D+E)
one=R.one,Counter()
def interval(m):
    return sorted({e for x,y,z in product(range(3),range(2),range(2))
                   if (e:=(m+3-x,m+x-y,1+y-z,z))==tuple(sorted(e,reverse=True))},reverse=True)
def dom(f,e):
    return sum(f)==sum(e) and all(sum(f[:i])>=sum(e[:i]) for i in range(1,len(f)))
def bottom(m,stable=False):
    # Stable diagram is represented at m=20; u=t^(m-4).
    assert not stable or m==20
    def binom(C,n,j,sgn,w):
        if not w and j: return
        b=int(stable and n>m//2)
        a=n-(m-4)*b
        assert a>=0
        g=gcd(gcd(a,b),j)
        assert g
        for h in divisors(g):
            C[a//g,b//g,j//g,h]+=sgn
    @cache
    def step(f,g,w):
        C=Counter()
        for i in range(len(g)):
            for j in range(i,len(g)):
                for l in range(f[i]-g[i]):
                    a=g[i]-g[j]+l
                    b=g[i]-f[j+1]+l
                    d=j-i
                    for n,s,p in ((a,d+1,1),(b+1,d,1),(a+1,d,-1),(b,d+1,-1)):
                        binom(C,n,s,p,w)
        return mulfac(R.one,+C),-C
    @cache
    def M(f,e,w):
        if not dom(f,e): return R.zero,Counter()
        if f==e or len(f)==1: return one
        if len(f)==2:
            gs=[(e[0],)]
        else:
            r=e[-1]-f[-1]
            if r<0: return R.zero,Counter()
            gs=[tuple(f[i]-d[i] for i in range(len(d)))
                for d in product(*(range(min(r,f[i]-f[i+1])+1) for i in range(len(f)-1)))
                if sum(d)==r]
        return add([times(step(f,g,w),M(g,e[:-1],w)) for g in gs if dom(g,e[:-1])])
    states=interval(m)
    L={}
    for e in states:
        terms=[M(states[0],e,False)]
        for f,B in L.items():
            if dom(f,e):
                p,D=times(B,M(f,e,True))
                terms.append((-p,D))
        L[e]=add(terms)
    return states,L
def show(m,stable=False):
    states,L=bottom(m,stable)
    p,D=L[states[-1]]
    print("m",m,"stable",stable,"states",len(states),"numerator terms",len(p),
          "denominator",dict(D),flush=True)
    from sympy import factor
    print("numerator:",factor(p.as_expr()),flush=True)
    return p,D
'''
with NamedTemporaryFile("w", prefix="mac_transition_", suffix=".py", dir=".", delete=False) as f:
    f.write(src)
    path=f.name
print("module:",path,flush=True)
exec(compile(src,path,"exec"))
for m,stable in [(2,False),(3,False),(20,True)]:
    show(m,stable)
```
