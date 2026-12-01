```python
from math import comb
from functools import lru_cache
import random, numpy as np, sympy as sp, time
# For a width-two poset every descent set of a naturally labeled linear
# extension is stable: three consecutive decreasing labels would be
# pairwise incomparable. A forced initial minimum bans position 1.
# Its Eulerian polynomial counts increasing matchings in a skew board
# of incomparable pairs A_i || B_j: each descent is a switchable BA.
def euler(lo,hi,n):
    bits=4*(n+len(lo))+8; dp=[1]*(n+1)
    for l,h in zip(lo,hi):
        a=0;nxt=[]
        for j in range(n+1):
            if l<j<=h:a+=dp[j-1]
            nxt.append(dp[j]+(a<<bits))
        dp=nxt
    v=dp[-1];mask=(1<<bits)-1;g=[]
    while v:g.append(v&mask);v>>=bits
    return tuple(g)
x=sp.symbols('x')
def bad(g):
    if len(g)<3:return False
    rr=np.roots(g[::-1])
    if max(abs(z.imag) for z in rr)<1e-7:return False
    p=sp.Poly.from_list(g[::-1],x)
    return sum(m for _,m in p.intervals())<p.degree()

rng=random.Random(92187);start=time.monotonic();gap=1;best=None
for z in range(120000):
    m=rng.randrange(5,19); n=rng.randrange(5,19);mode=z%4
    if mode==0:
        l=sorted(rng.randrange(n+1) for i in range(m));h=sorted(rng.randrange(n+1) for i in range(m))
        lo=[min(a,b) for a,b in zip(l,h)];hi=[max(a,b) for a,b in zip(l,h)]
    if mode==1:
        t=rng.randrange(1,m);v=rng.randrange(1,n);lo=[0]*t+[v]* (m-t);hi=[v]*t+[n]*(m-t)
        for i in range(rng.randrange(1,5)):
            if rng.randrange(2):hi[rng.randrange(t)]=rng.randrange(v,n+1)
            else:lo[rng.randrange(t,m)]=rng.randrange(v+1)
        lo.sort();hi.sort()
    if mode==2:
        t,u=sorted(rng.sample(range(1,m),2));v,w=sorted(rng.sample(range(1,n),2))
        lo=[0]*t+[v]*(u-t)+[w]*(m-u);hi=[v]*t+[w]*(u-t)+[n]*(m-u)
        for i in range(rng.randrange(1,5)):
            j=rng.randrange(m);lo[j]=rng.randrange(lo[j]+1);hi[j]=rng.randrange(hi[j],n+1)
        lo.sort();hi.sort()
    if mode==3:
        t,u=sorted(rng.sample(range(1,m),2));v,w=sorted(rng.sample(range(1,n),2))
        lo=[0]*u+[v]*(m-u);hi=[w]*t+[n]*(m-t)
        if rng.randrange(2):lo=lo[1:];hi=hi[1:]
    g=euler(lo,hi,n)
    if bad(g):
        print("Width-two obstruction found",lo,hi,n,g,flush=True);break
else:print("none")
print("seconds",round(time.monotonic()-start,1))
```

