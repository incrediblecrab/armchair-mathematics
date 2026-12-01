```python
from collections import Counter,defaultdict
from itertools import combinations
from functools import lru_cache
from math import comb
import time
start=time.monotonic()
V=range(1,32); ALL=sum(1<<i for i in V)
hyp=[sum(1<<i for i in V if (a&i).bit_count()%2==0) for a in V]
through=[[j for j,h in enumerate(hyp) if h>>i&1] for i in range(32)]
def colors(s):
    hc=[(h&s).bit_count() for h in hyp]
    codes=[1<<(4*t) for t in hc]
    # At most 15 hyperplanes through a nonzero vector, so base 16 is enough
    return (0,)+tuple(2*sum(codes[j] for j in through[i])+((s>>i)&1) for i in V)

def equiv(a,b):
    targets=defaultdict(list)
    for i in V:targets[b[i]].append(i)
    order=sorted(V,key=lambda i:len(targets[a[i]]))
    span=[0];levels=[]
    for i in order:
        if i not in span:
            ns=[i^j for j in span]
            levels.append((targets[a[i]],[a[j] for j in ns]))
            span+=ns
    def rec(k,sp):
        if k==5:return True
        cand,cs=levels[k]
        for j in cand:
            if j not in sp:
                ext=[j^x for x in sp]
                if all(b[x]==c for x,c in zip(ext,cs)) and rec(k+1,sp+ext):return True
        return False
    return rec(0,[0])

sets=[0];allsets=[0]
for k in range(1,16):
    table=defaultdict(list); seen=set();ns=[]
    for s in sets:
        for i in V:
            if s>>i&1:continue
            u=s|1<<i
            if u in seen:continue
            seen.add(u)
            c=colors(u); bucket=table[tuple(sorted(c))]
            if not any(equiv(a,c) for a in bucket):bucket.append(c);ns.append(u)
    sets=ns;allsets.extend(sets)
    print(k,len(sets),round(time.monotonic()-start,1),flush=True)
subsp={0:0}
for r in range(5):
    for s in list(subsp):
        if subsp[s]!=r:continue
        vs=[0]+[i for i in V if s>>i&1]
        for i in V:
            if not s>>i&1:subsp[s|sum(1<<(i^j) for j in vs)]=r+1
@lru_cache(None)
def rank(s):
    base=[]
    while s:
        b=s&-s;s-=b;x=b.bit_length()-1
        for y in base:x=min(x,x^y)
        if x:base.append(x)
    return len(base)
def poly(s):
    L=sorted({s&t for t in subsp},key=int.bit_count);F={}
    for t in L:
        r=rank(t)
        if not r:F[t]=(1,);continue
        f=[0]*(r+1);h=[0]*r
        for u,p in F.items():
            if u&t!=u:continue
            d=r-rank(u);sgn=1 if d%2 else -1
            for i,a in enumerate(p):
                v=sgn*a
                for j in range(i,i+d):h[j]+=v;f[j]+=v
                f[i+d]+=v
        F[t]=f
    return h
hist=Counter()
for u in allsets:
    for s in (u,ALL^u):
        if rank(s)!=5:continue
        a,b,c,b1,a1=poly(s);assert (a,b)==(a1,b1)
        g1=b-4*a;g2=c-2*b+2*a
        assert min(a,g1,g2)>0
        D=g1*g1-4*a*g2
        hist[D]+=1
print('rank five binary:',hist.total(),'min discriminant:',min(hist),'#attaining',hist[min(hist)],'seconds',time.monotonic()-start)
```

