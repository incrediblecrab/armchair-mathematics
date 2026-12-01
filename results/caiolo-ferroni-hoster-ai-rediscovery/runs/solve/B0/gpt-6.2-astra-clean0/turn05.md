```python
from math import comb, log, exp
from collections import defaultdict
from functools import lru_cache
import random, numpy as np, sympy as sp, time
rng=random.Random(57140)
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
def Ffrom(r,subs):
    f=[0]*(r+2)
    for d,c,h in subs:
        v=c if d%2 else -c
        for j,b in enumerate(h):
            z=v*b;f[j]+=z;f[j+d+1]-=z
    for j in range(1,r+1):f[j]+=f[j-1]
    return f[:r+1]
def Hfrom(F,r,subs):
    h=F.copy()
    for d,c,b in subs:
        v=-c if d%2 else c
        for j,u in enumerate(b):h[d+j]+=v*u
    assert h.pop()==0 and h==h[::-1]
    return h
def nested(ranks,sizes):
    r=ranks[-1]
    counts=[{(0,0):1}]
    for j,(t,n) in enumerate(zip(ranks[1:],sizes),1):
        row=defaultdict(int)
        for (k,a),v in counts[-1].items():
            for s in range(min(n,t-1-ranks[k]-a)+1):row[k,s+a]+=v*C(n,s)
        row[j,0]=1;counts.append(row)
    @lru_cache(None)
    def calc(k,s):
        d=ranks[k]+s
        if d==0:return [1]
        sub=[]
        for (i,u),v in counts[k].items():
            for j in range(s+1):
                e=d-ranks[i]-u-j
                if e:sub.append((e,v*C(s,j),calc(i,u+j)))
        F=Ffrom(d,sub)
        return Hfrom(F,d,sub) if d==r else F
    return calc(len(sizes),0)
def gamma(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):g.append(h[j]-sum(v*comb(d-2*i,j-i) for i,v in enumerate(g)))
    return g
near=(1e90,None); tests=0
def check(h,name):
    global near,tests
    g=gamma(h); d=len(g)-1;tests+=1
    if d<2:return
    a=(log(g[0])-log(g[-1]))/d
    rt=np.roots([exp(log(v)+i*a-log(g[0])) for i,v in reversed(list(enumerate(g)))])
    if max(abs(rt.imag)/(1e-100+abs(rt.real)))>1e-6:
        t=sp.Symbol("t"); f=sp.Poly.from_list(g[::-1],t)
        if sum(m for _,m in f.intervals())<d:
            print("EXACT HIT",name,h,g,flush=True);raise SystemExit
    z=sorted(abs(rt))
    cl=min(v/u-1 for u,v in zip(z,z[1:]))
    if cl<near[0]:near=(cl,(name,[float(i) for i in z]))
print(nested([0,3],[4]),flush=True)
start=time.monotonic()
while tests<25000 and time.monotonic()-start<225:
    r=rng.randint(5,25)
    ranks=[0]+sorted(rng.sample(range(1,r),rng.randint(0,min(9,r-1))))+[r]
    sizes=[v-u+rng.choice([0,0,1,2,7,30,300,10**4,10**8,10**16]) for u,v in zip(ranks,ranks[1:])]
    check(nested(ranks,sizes),('nested',ranks,sizes))
print('nested tested',tests,'closest',near,flush=True)
``` 

