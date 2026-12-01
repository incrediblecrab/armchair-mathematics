```python
# Natural matroids of integral polymatroids. Points in group i are generic
# in a coordinate subspace with support C_i, followed by global truncation.
# Vary the size of each clone class independently by orders of magnitude.
import itertools, random, time
from functools import cache
from math import comb,prod
import sympy as sp
x=sp.Symbol("x")
def trial(C,N,r):
    m=len(C)
    inds=[tuple(i for i in range(m) if s>>i&1) for s in range(1,1<<m)]
    from functools import reduce
    import operator
    caps=[min(r,reduce(operator.or_,(C[i] for i in I)).bit_count()) for I in inds]
    flats=[set() for _ in range(r+1)]
    # Every flat is the closure of an independent set; a saturated constraint
    # spans all elements in every group it involves.
    def gen(a,k):
        if len(a)==m:
            b=list(a)
            for I,d in zip(inds,caps):
                t=sum(a[i] for i in I)
                if t>d:return
                if t==d:
                    for i in I:b[i]=N[i]
            flats[sum(a)].add(tuple(b));return
        for j in range(min(k,N[len(a)],C[len(a)].bit_count())+1):
            gen(a+(j,),k-j)
    gen((),r)
    if not flats[-1]:return None
    F=[]; tops=[]
    for d,layer in enumerate(flats):
        tops.append(len(F))
        for b in layer:
            if d==0:F.append((d,b,[1]));continue
            p=[0]*(d+1); z=[0]*(d+1)
            for j,a,f in F[:tops[-1]]:
                if not all(v<=w for v,w in zip(a,b)):continue
                k=d-j
                n=prod(comb(w,v) for v,w in zip(a,b))*(-1)**(k+1)
                for i,u in enumerate(f):
                    z[i]+=n*u
                    for t in range(k+1):p[i+t]+=n*u
            F.append((d,b,p))
            if d==r:
                h=[u-v for u,v in zip(p,z)][1:]
                assert h==h[::-1]
                return h
def gamma(h):
    d=len(h)-1;g=h[:d//2+1]
    for i in range(len(g)):
        for j in range(i+1,len(g)):g[j]-=g[i]*comb(d-2*i,j-i)
    return g
def real(g):
    if len(g)==3:return g[1]**2>=4*g[0]*g[2]
    p=sp.Poly.from_list(g[::-1],x)
    return all(t.count_roots(-sp.oo,0)==t.degree() for t,e in p.sqf_list()[1])
print('single class U(3,4)',trial([7],[4],3),flush=True)
rng=random.Random(582);start=time.monotonic();tests=0;bad=None;tight=1
while time.monotonic()-start<210:
    r=rng.choice([5,5,6,6,7,8]);m=rng.choice([3,3,4,4,5]); ambient=r+rng.randrange(3)
    C=[sum(1<<j for j in rng.sample(range(ambient),rng.randrange(1,r))) for _ in range(m)]
    N=[rng.choice([s.bit_count(),s.bit_count()+1,9,101,10**5,10**9]) for s in C]
    h=trial(C,N,r)
    if h is None:continue
    g=gamma(h);tests+=1
    if len(g)==3:tight=min(tight,1-4*g[0]*g[2]/g[1]**2)
    if not real(g):bad=(C,N,r,h,g);break
print('Coordinate subspace natural matroids',tests,'failure',bad,'tightest quadratic',tight)
```
