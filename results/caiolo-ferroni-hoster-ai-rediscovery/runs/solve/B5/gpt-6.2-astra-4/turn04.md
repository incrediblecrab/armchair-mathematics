```python
from functools import lru_cache as C
from collections import Counter
from math import comb,log,exp
import numpy as np, random, time
C=C(None)
def pg(r,q=1): return ('p',r,q if r>=2 else 1)
def cut(m,k):
    if k>=m[1]: return m
    if k<2: return pg(k)
    return ('t',k,m if m[0]!='t' else m[2])
def cone(m,q):
    if m[1]<2 or m[0]=='p' and m[2]==q: return pg(m[1]+1,q)
    return ('c',m[1]+1,m,q)
def join(m,n):
    if m[1]*n[1]==0: return m if m[1] else n
    if m[0]==n[0]=='p' and m[2]==n[2]==1: return pg(m[1]+n[1])
    return ('d',m[1]+n[1],*sorted((m,n)))
@C
def gauss(n,k,q):
    if k==0 or k==n: return 1
    if q==1: return comb(n,k)
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)
@C
def level(m,k):
    t,r=m[:2]
    if k==0 or k==r: return ((pg(0) if k==0 else m,1),)
    if t=='p':
        q=m[2]; return ((pg(k,q),gauss(r,k,q)),)
    if t=='t': return level(m[2],k)
    z=Counter()
    if t=='c':
        n,q=m[2:]
        for b,v in level(n,k): z[b]+=v*q**k
        for b,v in level(n,k-1): z[cone(b,q)]+=v
    else:
        n,o=m[2:]
        for j in range(max(0,k-o[1]),min(k,n[1])+1):
            for b,v in level(n,j):
                for c,w in level(o,k-j): z[join(b,c)]+=v*w
    return tuple(z.items())
@C
def pol(m):
    r=m[1]
    if r==0: return (1,),(1,)
    f=[0]*(r+1); h=f.copy()
    for k in range(r):
        row=[0]*(k+1)
        for b,v in level(m,k):
            for i,g in enumerate(pol(b)[1]): row[i]+=v*g
        sign=(-1)**(r-k-1)
        for i,g in enumerate(row):
            h[i]-=sign*g
            for j in range(r-k+1): f[i+j]+=sign*g
    h=[a+b for a,b in zip(h,f)]
    assert h[0]==0 and h[1:]==h[:0:-1]
    return tuple(h[1:]),tuple(f)
def gamma(h):
    d=len(h)-1; out=[]
    for i in range(d//2+1):
        out.append(h[i]-sum(comb(d-2*j,i-j)*v for j,v in enumerate(out)))
    return tuple(out)
def quality(g):
    if len(g)<3: return 100,False
    scale=(log(g[0])-log(g[-1]))/(len(g)-1)
    cs=[exp(log(a)-log(g[0])+i*scale) for i,a in enumerate(g)]
    roots=np.sort(np.roots(cs[::-1]))
    bad=max(abs(z.imag)/(1+abs(z.real)) for z in roots)>1e-6
    return min(abs(roots[i]/roots[i+1]-1) for i in range(len(roots)-1)),bad
print('test',pol(cut(pg(4),3)))
rng=random.Random(741); best=(100,None); n=0
start=time.time()
while time.time()-start<65 and n<6500:
    r=rng.randint(5,14)
    def part():
        d=rng.randint(2,r+2)
        q=rng.choice([1,1,2,3,7,31,1024,65537])
        return cut(pg(d+rng.choice([0,0,1,4,8]),q),d)
    m=part()
    for _ in range(rng.choice([1,1,2,3])):
        if rng.random()<.30:
            # q-cone recurrence; formal q can be tested, but a counterexample needs compatible representation
            m=cone(m,rng.choice([2,4,32,1024]))
        else:
            m=join(m,part())
        m=cut(m,rng.randint(5,r))
    m=cut(m,r)
    g=gamma(pol(m)[0]); s,b=quality(g); n+=1
    if s<best[0]: best=s,(m,g)
    if b: print('candidate',m,g);break
    if level.cache_info().currsize>150000: level.cache_clear();pol.cache_clear()
print(n,best)
```

