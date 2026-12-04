```python
from pathlib import Path
from tempfile import mkdtemp
import sys
wd = Path(mkdtemp(prefix="anchor33_", dir=".")).resolve()
print("work directory:", wd)
src = r'''
from itertools import product, permutations, combinations
from collections import Counter
from math import prod

def comp(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for t in comp(n-i,k-1):
                yield (i,)+t

def profiles():
    for s in range(5):
        for z in range((1+s)//2+1):
            for b in comp(1+s-2*z,5):
                for d in comp(s,5):
                    p=tuple(zip(b,d))
                    if any(tuple(p[(j+h*i)%5] for i in range(5))<p
                           for j in range(5) for h in (1,-1)): continue
                    u=[13-bi-di for bi,di in p]
                    v=[u[i]+u[(i-1)%5]+u[(i+1)%5]-u[(i-2)%5]-u[(i+2)%5] for i in range(5)]
                    if min(v)<2 or any(x%2 for x in v): continue
                    a=tuple(x//2 for x in v)
                    if sum(x*y for x,y in zip(a,d))<=9:
                        yield s,z,b,d,a

def xgraphs(h):
    t=len(h)
    pairs=[(i,j) for i in range(t) for j in range(i) if h[i]<0 or h[i]!=h[j]]
    perms=[p for p in permutations(range(t)) if all(h[i]==h[p[i]] for i in range(t))]
    seen=set()
    for m in range(1<<len(pairs)):
        if m in seen: continue
        g=[0]*t
        for k,(i,j) in enumerate(pairs):
            if m>>k&1:
                g[i]|=1<<j
                g[j]|=1<<i
        if any((g[i]>>j&1) and (g[i]&g[j]) for i,j in pairs): continue
        for p in perms:
            seen.add(sum(((g[p[i]]>>p[j])&1)<<k for k,(i,j) in enumerate(pairs)))
        yield tuple(g)

def rowcases():
    for ip,(s,z,b,d,a) in enumerate(profiles()):
        if any(a[i]+a[(i+2)%5]>13 for i in range(5)): continue
        h=tuple(i for i in range(5) for _ in range(b[i]))+(-1,)*z
        t=len(h)
        anch=tuple(sum(1<<x for x in range(t) if h[x]==i) for i in range(5))
        q=9-sum(x*y for x,y in zip(a,d))
        for g in xgraphs(h):
            masks=[[m for m in range(1<<t)
                    if not (m & (anch[(i-1)%5]|anch[(i+1)%5]))
                    and all(not(m>>x&1 and m&g[x]) for x in range(t))]
                   for i in range(5)]
            rows=[]
            for x in range(t):
                cap=[max((m.bit_count() for m in masks[i] if m>>x&1),default=0)
                     for i in range(5)]
                ranges=[range(int(h[x]==i),a[i]+int(h[x]==i)) if cap[i] else (0,)
                        for i in range(5)]
                R=[]
                for n in product(*ranges):
                    delta=13-g[x].bit_count()-sum(n)
                    if not 0<=delta<=q: continue
                    # Every blue x,c_i needs a red common neighbour.
                    if any(h[x]!=i and not ((g[x]&anch[i]) or n[(i-1)%5] or n[(i+1)%5])
                           for i in range(5)): continue
                    # x and the non-neighbours of x in A_i U A_{i+2} are independent.
                    if any(a[i]+a[(i+2)%5]-n[i]-n[(i+2)%5]>=13 for i in range(5)): continue
                    loss=sum(n[i]*max(0,b[i]+n[(i-1)%5]+n[(i+1)%5]-cap[i])
                             for i in range(5))
                    if loss+delta>q: continue
                    R.append((delta,n))
                if not R: break
                rows.append(R)
            if len(rows)==t:
                yield ip,(s,z,b,d,a),h,anch,q,g,masks,rows
'''
(wd/"anchor.py").write_text(src)
sys.path.insert(0,str(wd))
from anchor import *
stats=Counter()
largest=[]
for ip,p,h,anch,q,g,masks,rows in rowcases():
    n=prod(map(len,rows))
    stats[p[0],"X graphs"]+=1
    stats[p[0],"row products"]+=n
    largest.append((n,ip,g,tuple(map(len,rows)),q))
print("profile count",len(list(profiles())))
print("single-row feasibility",sorted(stats.items()))
print("largest surviving row systems",sorted(largest,reverse=True)[:20])
```
