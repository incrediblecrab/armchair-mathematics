```python
from pathlib import Path
p=Path('/tmp/cfh_search.py')
with p.open('a') as f: f.write('''
from math import factorial
def affine(r,q):
    if r<2: return geom(r)
    return ('a',r,q)
def dow(r,m):
    if r<2: return geom(r)
    return ('d',r,m)
@memo(None)
def parts(n,k=1):
    if not n: return ((),)
    return tuple((i,)+l for i in range(k,n+1) for l in parts(n-i,i))
def more_subs(M):
    r=rk(M); t=M[0]
    if t=='a':
        q=M[2]
        return {one:1, **{affine(k,q):qb(r-1,k-1,q)*q**(r-k) for k in range(1,r+1)}}
    if t=='d':
        m=M[2]
        D=Counter()
        for z in range(r+1):
            for b in parts(r-z):
                c=factorial(r)//factorial(z)
                for i in b: c//=factorial(i)
                for j in Counter(b).values(): c//=factorial(j)
                N=prod(dow(z,m),*(dow(s-1,1) for s in b))
                D[N]+=c*m**(r-z-len(b))
        return dict(D)
    raise ValueError(M)
''')
exec(p.read_text())
import random,time
random.seed(123)
def sample(r,depth):
    if depth<=0 or random.random()<.30:
        q=random.choice([2,4,11,101,1009])
        k=random.randrange(4)
        return (geom(r,q) if k==0 else affine(r,q) if k==1 else 
                dow(r,random.choice([1,3,101])) if k==2 and r<=7 else trunc(geom(r+random.randrange(0,20)),r))
    if random.random()<.5:
        return trunc(sample(r+random.randrange(1,4),depth-1),r)
    a=random.randint(1,r-1)
    return prod(sample(a,depth-1) if a>1 else geom(1),sample(r-a,depth-1) if r-a>1 else geom(1))
t=time.monotonic(); i=0; found=None
while time.monotonic()-t<145 and i<4000:
    M=sample(random.randrange(5,14),random.randrange(2,5))
    g=gam(M)[0]
    if min(g)<=0 or (quality(g)>1e-5 and not exactrr(g)):
        found=(M,g); break
    i+=1
    if i%200==0:
        for fn in (gam,subs): fn.cache_clear()
print("checked",i,"found",found,"time",time.monotonic()-t)
```

