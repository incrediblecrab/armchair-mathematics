```python
from math import comb, factorial
from functools import lru_cache
from collections import Counter
import random,time
C=lru_cache(None)
def B(r):return ('B',r,r)
def U(r,n):return B(r) if r==n else ('U',r,n)
def PG(r,q):return B(r) if r<2 else ('P',r,(q**r-1)//(q-1),q)
def T(m,r):
    if r==m[1]:return m
    if m[0] in ('B','U'):return U(r,m[2])
    if m[0]=='T':return T(m[3],r)
    return ('T',r,m[2],m)
def DB(m,b):
    if b==0:return m
    if m[0]=='B':return B(m[1]+b)
    if m[0]=='D':return DB(m[3],m[4]+b)
    return ('D',m[1]+b,m[2]+b,m,b)
def cone(m,w,section,apex):
    if not m[1]:return B(1) if apex else B(0)
    if m[1]==1 and m[2]==1:return U(2,w+section+apex)
    return ('C',m[1]+1,m[2]*(w+section)+apex,m,w,section,apex)
@C
def gb(n,k,q):
    if k==0 or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

# F_j(m): ordered independent j-tuples over a bottom flat X, grouped
# by X, for which closure(X union tuple) is the top flat of m.
@C
def prefixes(m,j):
    if j==0:return ((m,1),)
    out=Counter()
    for a,z in layer(m,m[1]-1):
        for x,v in prefixes(a,j-1):
            out[x]+=v*z*(m[2]-a[2])
    return tuple(out.items())
@C
def layer(m,i):
    g,r,n=m[:3]
    if i==0:return ((B(0),1),)
    if i==r:return ((m,1),)
    if g in ('B','U'):return ((B(i),comb(n,i)),)
    if g=='P':return ((PG(i,m[3]),gb(r,i,m[3])),)
    if g=='T':return layer(m[3],i)
    u=Counter()
    if g=='D':
        a,b=m[3:]
        for j in range(max(0,i-b),min(i,a[1])+1):
            for x,z in layer(a,j):u[DB(x,i-j)]+=z*comb(b,i-j)
    if g=='C':
        a,w,s,p=m[3:]
        # Flats whose span contains apex. If the apex point itself was
        # omitted, its singleton is the sole missing flat (w>=2).
        if i>1 or p:
            for x,z in layer(a,i-1):u[cone(x,w,s,p)]+=z
        for y,z in layer(a,i):
            for j in (range(i+1) if s else [i]):
                for x,v in prefixes(y,j):
                    assert v%factorial(j)==0
                    u[DB(x,j)]+=z*(v//factorial(j))*w**j
    return tuple(u.items())
@C
def flag(m):
    r=m[1];a=[1]*(1<<max(r-1,0))
    for j in range(1,r):
        b=1<<(j-1)
        for F,n in layer(m,j):
            for t,v in enumerate(flag(F)):a[b+t]+=n*v
        for t in range(b):a[b+t]-=1
    return a
def test(m):
    h=flag(m).copy();r=m[1];N=len(h)
    for i in range(r-1):
        k=1<<i
        for j in range(k,N):
            if k&j:h[j]-=h[j-k]
    g=[0]*((r-1)//2+1)
    for s in range(N//2):
        if not s&(s>>1):g[s.bit_count()]+=h[N-1-s]
    a,b,c=g[:3]
    if len(g)==3:D=b*b-4*a*c;den=b*b
    else:
        d=g[3];D=b*b*c*c-4*a*c**3-4*d*b**3-27*a*a*d*d+18*a*b*c*d;den=b*b*c*c
    # Test the stronger pairwise inequality on disjoint ascent positions.
    for i in range(r-2):
        for j in range(i+2,r-2):
            u,v=1<<i,1<<j
            if h[N-1-u]*h[N-1-v]<a*h[N-1-u-v]:
                return D/den,False,g
    return D/den,True,g
rng=random.Random(230); start=time.monotonic();n=bad=0;best=(2,None);bad_ex=None
for it in range(100000):
    r=rng.randint(2,5)
    m=rng.choice([U(r,rng.choice([r+1,19,10**5])),PG(r,rng.choice([2,4,127,2**24]))])
    for step in range(rng.randint(1,5)):
        w=rng.choice([2,3,7,67,10**4,10**11])
        m=cone(m,w,rng.randrange(2),rng.randrange(2))
        if m[1]>8 or rng.random()<.17:m=T(m,rng.randint(3,min(7,m[1])))
    if m[1]>=5:
        s,ok,g=test(m);n+=1
        if not ok:
            bad+=1
            if bad_ex is None:bad_ex=m
        if s<best[0]:best=s,m
        if s<0:print("FOUND",m,g,flush=True);quit()
    if it%100==0:
        layer.cache_clear();prefixes.cache_clear();flag.cache_clear()
        if time.monotonic()-start>200:break
print("Exact discriminants:",n,"closest:",best,"pair condition failures:",bad,bad_ex)
```
