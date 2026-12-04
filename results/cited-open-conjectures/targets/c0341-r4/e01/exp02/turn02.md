```python
from pathlib import Path
import sys
work = next(p for p in sorted(Path(".").glob("squarecap_*")) if (p/"caps.py").is_file())
sys.path.insert(0,str(work.resolve()))
(work/"seqcap.py").write_text(r'''
import random
import numpy as np
import caps as c

def draw(name,k,seed,style):
    rng=random.Random(seed)
    g=2*k+3
    d=np.full((24,24),10**7,dtype=np.int64)
    np.fill_diagonal(d,0)
    def link(i,j,w):
        t=d[:,i,None]+w+d[None,j,:]
        np.minimum(d,np.minimum(t,t.T),out=d)
    def path(u,v,w):
        for p in range(2):
            link(2*u+p,2*v+(p^(w%2)),w)
    x={}
    for u,v in sorted(c.R):
        path(u,v,1); x[u,v]=k+1
    es=[e for e in c.cores[name] if e not in c.R]
    rng.shuffle(es)
    if style in (3,4):
        # Break diagonal symmetry on purpose: constrain the 0,2 neighborhoods first.
        es.sort(key=lambda e: (not bool(set(e)&{0,2}),bool(set(e)&{1,3})))
    for u,v in es:
        # Even route 2s and odd route g-2s. Each must close no odd walk <g
        # with an existing opposite-parity path. Together they close a g-cycle.
        lo=max(1,(g-int(d[2*u,2*v+1])+1)//2)
        hi=min(k+1,int(d[2*u,2*v])//2)
        assert lo<=hi,(u,v,lo,hi)
        if style in (0,3): s=rng.randint(lo,hi)
        elif style in (1,4): s=rng.choice([lo,hi])
        elif style==2: s=max(lo,min(hi,round(rng.gauss(g/3,g/12))))
        else: s=rng.choice([lo,hi,rng.randint(lo,hi)])
        x[u,v]=s
        path(u,v,2*s); path(u,v,g-2*s)
    return x
''')
import caps as c, seqcap as sc
import time, itertools, collections
start=time.monotonic()
counts=collections.Counter()
unusual=[]
restored=[]
finished=0
for rep,n,k,style in itertools.product(range(25),("I","C"),(2,4,8,15),range(6)):
    if time.monotonic()-start>235: break
    seed=100000*rep+1000*k+10*style+int(n=="I")
    x=sc.draw(n,k,seed,style)
    routes=c.lengths(k,x)
    N,M,g=c.actual(routes,True)
    assert g==2*k+3
    ans=c.interval(k,routes)
    key=tuple(map(str,ans))
    counts[n,k,key]+=1
    if key!=("-1","1") and len(unusual)<8:
        unusual.append((n,k,seed,style,key,tuple(x[e] for e in c.cores[n])))
    if ans[0]=="infeasible" or not ans[0]<=0<=ans[1]:
        print("HIT",n,k,seed,style,N,M,g,ans,sorted(x.items()),flush=True)
        break
    if n=="I" and style==0 and rep==0:
        rr=c.lengths(k,x,"short")
        rr[0,2]=[2,2*k+1]
        nn,mm,gg=c.actual(rr,False)
        assert gg==2*k+3
        aa=c.interval(k,rr)
        restored.append((k,nn,mm,gg,tuple(map(str,aa))))
    finished+=1
    if finished%200==0: print("completed",finished,flush=True)
print("exact interval counts",sorted(counts.items()),flush=True)
print("first nonmaximal intervals",unusual,flush=True)
print("single-route I, restored diagonal; k,n,m,odd girth,interval",restored,flush=True)
```
