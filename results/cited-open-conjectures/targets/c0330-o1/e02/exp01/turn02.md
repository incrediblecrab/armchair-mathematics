```python
import itertools as it
import math
from collections import Counter, defaultdict
from pathlib import Path
import tempfile
import networkx as nx

stage2 = r'''
import itertools as it
import math
from collections import Counter, defaultdict
import networkx as nx

def wshapes():
    # Coordinates of a two-cover presentation: internal edge, numbers
    # adjacent to neither, first only, second only, and both.
    def presentation(f,i,j):
        if any(f[u]&~((1<<i)|(1<<j)) for u in range(len(f)) if u not in (i,j)):
            return None
        a,b,c,z=0,0,0,0
        for u in range(len(f)):
            if u in (i,j): continue
            typ=((f[u]>>i)&1)+2*((f[u]>>j)&1)
            if typ==0: z+=1
            if typ==1: a+=1
            if typ==2: b+=1
            if typ==3: c+=1
        return (f[i]>>j&1,z,min(a,b),max(a,b),c)

    for e,z,a,b,c in it.product(range(2), range(8), range(8), range(8), range(8)):
        if a>b or e+b+c>7 or a+b+2*c+e<2: continue
        s=z+a+b+c
        if not 4<=s<=28: continue
        f=[e<<1,e]+[0]*z+[1]*a+[2]*b+[3]*c
        for u in range(2,len(f)):
            if f[u]&1: f[0]|=1<<u
            if f[u]&2: f[1]|=1<<u
        covers=[]
        keys=[]
        for i,j in it.combinations(range(len(f)),2):
            key=presentation(f,i,j)
            if key is not None:
                keys.append(key); covers.append((1<<i)|(1<<j))
        if min(keys)!=(e,z,a,b,c): continue
        rows=sorted({r for cv in covers for r in (0,cv,cv&-cv,cv^(cv&-cv))})
        active=0
        for r in rows: active|=r
        if any(not t and not (active>>u&1) for u,t in enumerate(f)): continue
        yield (e,z,a,b,c), f, rows

def ashapes():
    return [tuple(sum(1<<j for j in g[i]) for i in range(7))
            for g in nx.graph_atlas_g() if len(g)==7]

def profile(B,f,rows):
    b=sum(x.bit_count() for x in B)//2
    h=sum(x.bit_count() for x in f)//2
    qmin=max(0,9+b-h)
    opts=[[r for r in rows if r.bit_count()<=B[i].bit_count()
           and all(f[j].bit_count()<7 for j in range(len(f)) if r>>j&1)]
          for i in range(7)]
    caps=[max(x.bit_count() for x in o) for o in opts]
    if sum(caps)<qmin: return
    active=0
    for o in opts:
        for x in o: active|=x
    if sum(7-x.bit_count() for i,x in enumerate(f) if active>>i&1)<qmin: return
    # Sparse-side bound for any fixed W vertex j: count contacts with j
    # by its residual degree, others by their row maxima.
    for j in range(len(f)):
        if 7-f[j].bit_count()+sum(max((x&~(1<<j)).bit_count() for x in o)
                                    for o in opts)<qmin: return
    return qmin,opts

def fastprofile(B,f,rows,cache):
    # Only B degrees enter profile(). Cache degree sequences in vertex order.
    key=tuple(sorted(x.bit_count() for x in B))
    if key not in cache:
        cache[key]=profile([(1<<x)-1 for x in key],f,rows)
    return cache[key]
'''
# Save only in a freshly allocated private temporary directory.
run = Path(tempfile.mkdtemp(prefix="p6_profiles_"))
(run/"stage2.py").write_text(stage2)
print("stage2:", run, flush=True)
exec(stage2)
gs=ashapes()
ws=list(wshapes())
print("A,W shape totals",len(gs),len(ws),flush=True)
cases=Counter()
largest=[]
for key,f,rows in ws:
    h=sum(x.bit_count() for x in f)//2
    cache={}
    nB=0; raw=0
    polycache={}
    for B in gs:
        p=fastprofile(B,f,rows,cache)
        if p is None: continue
        qmin,opts=p
        sig=(qmin,tuple(tuple(Counter(r.bit_count() for r in o)[i] for i in range(3)) for o in opts))
        if sig not in polycache:
            poly=[1]
            for ns in sig[1]:
                new=[0]*(len(poly)+2)
                for i,x in enumerate(poly):
                    for j,y in enumerate(ns): new[i+j]+=x*y
                poly=new
            polycache[sig]=sum(poly[qmin:])
        nB+=1; raw+=polycache[sig]
    cases[h]+=nB
    if raw: largest.append((raw,nB,key,h,len(f)-2,len(rows)))
print("A,W pairs by h",sorted(cases.items()))
print("raw layouts upper bound",sum(z[0] for z in largest),"W shapes contributing",len(largest))
print("largest (raw,nB,key,h,s,row options)",sorted(largest,reverse=True)[:22])
```
