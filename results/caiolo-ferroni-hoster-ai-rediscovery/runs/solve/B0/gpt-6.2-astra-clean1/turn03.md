```python
from math import comb, log
from itertools import product
from random import Random
import numpy as np
rng=Random(72)
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def qc(n,k,q):
    a=b=1
    for i in range(min(k,n-k)):
        a*=q**(n-i)-1;b*=q**(i+1)-1
    return a//b
# Each row lists counts of subflats by type; last row is the top.
def geo(r,q=1,aff=False):
    return list(range(r+1)),[{i:1 if i==0 else C(j,i) if q==1 else q**(j-i)*qc(j-1,i-1,q) if aff else qc(j,i,q) for i in range(j+1)} for j in range(r+1)]
def uni(r,n):
    a,z=geo(r);z[-1]={**{i:C(n,i) for i in range(r)},r:1}
    return a,z
def tr(m,r):
    a,z=m
    if r==a[-1]:return m
    ids=[i for i,k in enumerate(a) if k<r]+[len(a)-1];d={i:k for k,i in enumerate(ids)}
    return [a[i] for i in ids[:-1]]+[r],[{d[k]:v for k,v in z[i].items() if k in d} for i in ids]
def pr(m,n,r):
    a,z=m;b,y=n
    ids=[(i,j) for i in range(len(a)) for j in range(len(b)) if a[i]+b[j]<r]+[(len(a)-1,len(b)-1)]
    d={v:k for k,v in enumerate(ids)}
    return [a[i]+b[j] for i,j in ids[:-1]]+[r],[{d[k,l]:v*w for k,v in z[i].items() for l,w in y[j].items() if (k,l) in d} for i,j in ids]
def cone(m,q):
    a,z=m; n=len(a)
    return a+[k+1 for k in a],z+[{**{k:v*q**a[k] for k,v in row.items()},**{n+k:v for k,v in row.items()}} for row in z]
def hcalc(m):
    a,z=m;r=a[-1]
    chains=[1]
    for j in range(1,len(a)):
        chains.append(sum(v*chains[k] for k,v in z[j].items() if a[k]==a[j]-1))
    b=chains[-1].bit_length()+r+2; unit=1<<b;mask=unit-1
    w=[(-1)**(1+i)*sum(1<<(b*k) for k in range(i+1)) for i in range(r+1)]
    fs=[1]
    for j in range(1,len(a)):
        fs.append(sum(v*fs[k]*w[a[j]-a[k]] for k,v in z[j].items() if k!=j))
    h=sum((v*fs[k]*(-1)**(r-a[k]))<<(b*(r-a[k])) for k,v in z[-1].items())
    return [(h>>(i*b))&mask for i in range(r)]
def gam(h):
    h=h.copy(); r=len(h)-1;g=[]
    for j in range(r//2+1):
        v=h[j];g.append(v)
        for k in range(r-2*j+1):h[j+k]-=C(r-2*j,k)*v
    assert not any(h)
    return g
def check(h):
    g=gam(h);lg=[log(i) for i in g]
    if len(g)==3 and g[1]**2<4*g[0]*g[2]:return -1
    sl=(lg[0]-lg[-1])/(len(g)-1)
    roots=sorted(np.roots(np.exp([v-lg[0]+j*sl for j,v in enumerate(lg)][::-1])),key=lambda t:t.real)
    if any(abs(v.imag)>1e-8*abs(v.real) for v in roots):
        import sympy as sp
        f=sp.Poly.from_list(g[::-1],sp.Symbol('x')).sqf_part()
        if f.count_roots(-sp.oo,0)!=f.degree():return -1
        return 0
    return min(log(abs(x/y)) for x,y in zip(roots,roots[1:]))
best={}
qs=[2,3,7,31,257,10007]
for t in range(3200):
    a,b=rng.choices(range(2,10),k=2)
    def mk(a):
        s=rng.randrange(4); q=rng.choice(qs); n=rng.choice([a+1,2*a,127,10001]);r=rng.randint(a,a+2)
        if s==0:return uni(a,n),f'U{a},{n}'
        if s==3:return geo(a),f'B{a}'
        return tr(geo(r,q,s==2),a),f'T{a}{"AG" if s==2 else "PG"}{r},{q}'
    m,ma=mk(a);l,la=mk(b); r=rng.randint(5,max(5,a+b));r=min(r,a+b)
    if r<5:continue
    for i in range(rng.randrange(3)):
        q=rng.choice(qs);m=cone(m,q);ma=f'c{q}({ma})'
    m=pr(m,l,r);h=hcalc(m);s=check(h)
    if r not in best or s<best[r][0]:best[r]=(round(s,6),ma,la)
    if s<0:print("HIT",r,ma,la,h,flush=True);break
print(best)
```

