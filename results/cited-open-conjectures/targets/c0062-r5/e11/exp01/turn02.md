```python
from pathlib import Path
import tempfile, sys, shutil, time
work = Path("/home/runner/work/_temp/w/hl3x4_87cdkzts")
sys.path.insert(0,str(work))
engine = r'''
from control import parts,cols,dom,digest
from collections import Counter
from functools import cache
from itertools import product
from math import prod

@cache
def strips(a,r,m):
    ap=a+(0,)
    return tuple(tuple(x for x in b if x) for b in
        product(*(range(ap[i+1],v+1) for i,v in enumerate(a)))
        if sum(b)==sum(a)-r and sum(x>0 for x in b)<=m)

@cache
def hooks(a,k):
    return Counter(k*(v-j)+cols(a)[j-1]-i
                   for i,v in enumerate(a) for j in range(1,v+1))

@cache
def psi(a,b,k):
    # Macdonald VI (7.13): product of b_b(s)/b_a(s) on R minus C.
    z=Counter()
    for i,v in enumerate(b):
        if v==a[i]: continue
        for j in range(1,v+1):
            if cols(a)[j-1]!=cols(b)[j-1]: continue
            leg=cols(b)[j-1]-i-1
            u=k*(v-j)+leg
            w=k*(a[i]-j)+leg
            z[u+1]+=1; z[u+k]-=1
            z[w+k]+=1; z[w+1]-=1
    return tuple(sorted((s,h) for s,h in z.items() if h))

@cache
def weight(a,b,k):
    z=hooks(a,k).copy()
    z.subtract(hooks(b,k)); z[1]-=sum(a)-sum(b)
    z.update(dict(psi(a,b,k)))
    return {s:h for s,h in z.items() if h}

def degree(a,k):
    return sum((s-1)*h for s,h in hooks(a,k).items())

def extract_plan(n,targets):
    roots=[(i,j) for i in range(3) for j in range(i+1,4)]
    need=set(targets)
    layers=[]
    for i,j in reversed(roots):
        rows=set()
        for u in need:
            for r in range(u[j]+1):
                v=list(u); v[i]+=r; v[j]-=r
                rows.add(tuple(v))
        ordered=sorted(rows,key=lambda u:(u[j],u))
        idx={u:h for h,u in enumerate(ordered)}
        pred=[]
        for u in ordered:
            v=list(u); v[i]+=1; v[j]-=1
            pred.append(idx.get(tuple(v),-1))
        layers.append((ordered,pred,need))
        need=rows
    orig=sorted(need)
    prev={u:h for h,u in enumerate(orig)}
    steps=[]
    for ordered,pred,keep in reversed(layers):
        idx={u:h for h,u in enumerate(ordered)}
        keep=sorted(keep)
        steps.append(([prev[u] for u in ordered],pred,[idx[u] for u in keep]))
        prev={u:h for h,u in enumerate(keep)}
    return ([tuple(sorted((x for x in u if x),reverse=True)) for u in orig],
            steps,[prev[u] for u in targets])

def extractor(plan,mon,Bbits):
    orig,layers,output=plan
    vals=[mon(u) for u in orig]
    for read,pred,keep in layers:
        old=[vals[i] for i in read]
        new=old.copy()
        for h,p in enumerate(pred):
            if p>=0:
                new[h]+=(new[p]<<Bbits)-old[p]
        vals=[new[i] for i in keep]
    return [vals[i] for i in output]

def make_branch(k,bits):
    @cache
    def factor(s):
        return (1<<(bits*s))-1

    @cache
    def weights(a,r,m):
        bs=strips(a,r,m)
        ws=[weight(a,b,k) for b in bs]
        den=Counter()
        for w in ws:
            for s,e in w.items(): den[s]=max(den[s],-e)
        D=prod(factor(s)**v for s,v in den.items() if v)
        terms=[]
        for b,w in zip(bs,ws):
            h=den.copy(); h.update(w)
            terms.append((b,prod(factor(s)**e for s,e in h.items() if e)))
        return D,terms

    @cache
    def mon(a,u):
        if not dom(a,u) or len(a)>len(u): return 0
        if a==u:
            return prod((factor(s)//factor(1))**e for s,e in hooks(a,k).items())
        D,terms=weights(a,u[-1],len(u)-1)
        v=sum(w*mon(b,u[:-1]) for b,w in terms)
        q,r=divmod(v,D)
        assert not r,(a,u,k)
        return q
    return mon,weights

def at_value(n,k,bits):
    targets=[b for b in parts(n) if len(b)==4]
    plan=extract_plan(n,targets)
    mon,ws=make_branch(k,bits)
    result=[]
    for a in parts(n,3):
        if len(a)!=3: continue
        vals=extractor(plan,lambda u:mon(a,u),bits)
        for b,v in zip(targets,vals):
            if dom(a,b): result.append((a,b,v))
            else: assert v==0
    return result
'''
(work/"engine.py").write_text(engine)
from engine import *
from control import pieri_control
controls=["c7084884fa72b0aca37ba3329a6ea5c70f260937ff5f28532efd7fe25ca98afa",
"5931bb99f446ec5f2cf5eaff15dbb33f3e3464af8f9619ed166e0e405fc0aed1",
"bf2a58b98687f70fddfd39a0bcc89366b664cff485fae99e5431fefb62226a0c"]
for k,ref in zip((2,3,4),controls):
    start=time.monotonic()
    R=at_value(16,k,1)
    h=digest(R)
    print("branch+extract n=16, k",k,len(R),h,h==ref,"seconds",round(time.monotonic()-start,2),flush=True)
    assert h==ref
print("native GMP options",shutil.which("g++"),Path("/usr/include/gmpxx.h").exists())
```
