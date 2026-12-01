```python
from functools import cache
from collections import Counter
from itertools import product
from math import comb,log
import numpy as np, random, time
from sympy import Poly, symbols, oo
x=symbols('x')
@cache
def gp(d):return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
def canon(n,E):
    adj=[[] for _ in range(n)]
    for i,j,w in E:adj[i].append((j,w));adj[j].append((i,w))
    def reps(i,p):return tuple(sorted((w,reps(j,i)) for j,w in adj[i] if j!=p))
    seen=set();re=[]
    for i in range(n):
        if i not in seen:
            a=[i];seen.add(i)
            for v in a:
                for j,_ in adj[v]:
                    if j not in seen:a.append(j);seen.add(j)
            re.append(min(reps(j,-1) for j in a))
    return tuple(sorted(re))
@cache
def aug(T):
    if not T:return (1,)
    E=[];n=0
    def load(t):
        nonlocal n
        i=n;n+=1
        for w,c in t:
            j=load(c);E.append((i,j,w))
        return i
    for t in T:load(t)
    c=[(-1)**n*v for v in gp(n+1)]
    for Z in range(1<<n):
        rem=[i for i in range(n) if (Z>>i)&1==0]
        if not rem:
            for j,u in enumerate(gp(n)):c[j]+=(-1)**(n+1)*u
            continue
        sub=[(i,j,w) for i,j,w in E if i in rem and j in rem]
        for mask in range(1<<len(sub)):
            d=Z.bit_count()+mask.bit_count()
            if not d:continue
            groups=dict(zip(rem,rem));v=(-1)**(d+1)
            for k,(i,j,w) in enumerate(sub):
                if mask>>k&1:
                    a,b=groups[i],groups[j]
                    groups={i:(a if j==b else j) for i,j in groups.items()};v*=w
            loc={a:k for k,a in enumerate(sorted(set(groups.values())))}
            e=[(loc[groups[i]],loc[groups[j]],w) for k,(i,j,w) in enumerate(sub) if not(mask>>k&1)]
            a=aug(canon(len(loc),e))
            for j,b in enumerate(a):
                for k,u in enumerate(gp(d)):c[j+k]+=u*b*v
    assert c[0]==0
    return tuple(c)
def score(g):
    if len(g)==3:return 4*(g[0]*g[2])/(g[1]**2)
    h=np.array([log(v) for v in g]);h-=h[0];h-=np.arange(len(g))*h[-1]/(len(g)-1)
    z=np.roots(np.exp(h[::-1]))
    if np.any(np.abs(z.imag)>1.e-6*np.maximum(1e-250,abs(z))):
        p=Poly.from_list(g[::-1],x).sqf_part()
        if p.count_roots(-oo,0)<p.degree():return 2
        return 0
    z=sorted(abs(z))
    return max(4*(u/v)/(1+u/v)**2 for u,v in zip(z,z[1:]) if v)
rng=random.Random(599);best={};t0=time.time()
for it in range(5000):
    r=rng.randrange(5,9)
    E=[(i,rng.randrange(i),rng.choice([1,1,7,251,65537,2**32])) for i in range(1,r)]
    g=aug(canon(r,E))[1:];v=score(g)
    if r not in best or v>best[r][0]:best[r]=(v,E)
    if v>1:print('FOUND',E,g);break
    if time.time()-t0>235:break
print(it+1,best)
```
