```python
import sys, os
work = "/tmp/wheelstrip_adyuyu2n"
sys.path.insert(0, work)
engine = r'''
from strip import faces, sectors, transfer
from functools import lru_cache

S = tuple(s for l in (0,1) for r in (0,1) for s in sectors(l,r))
succ = {e:tuple(r for r in S if e[1]==r[0]) for e in S}
def width(e): return 4**(2+e[0]+e[1])
def bitstate(e,l,r): return 1 << (l*4**(1+e[1])+r)

@lru_cache(None)
def rows(e,r):
    m=transfer(e,r,15)
    result=[]
    for a,b in zip(m.indptr,m.indptr[1:]):
        z=0
        for j in m.indices[a:b]: z |= 1<<int(j)
        result.append(z)
    return tuple(result)

@lru_cache(120000)
def apply(e,r,z):
    row=rows(e,r)
    ans=0
    while z:
        b=z&-z
        ans |= row[b.bit_length()-1]
        z-=b
    return ans

@lru_cache(None)
def fresh(r):
    # The first two x colors are fixed to 1 and 2.
    return sum(1<<j for j in range(width(r)) if j%4 not in (1,2))

def start(a):
    assert a[:2]==(0,1)
    w=width(a)
    out=0
    for j,y in enumerate((0,3)):
        u=bitstate(a,1,2+4*y)
        out|=(u | ((u if a[3]&1 else 0)<<w))<<(2*j*w)
    return out

@lru_cache(160000)
def advance(e,r,z):
    w,v=width(e),width(r)
    mask=(1<<w)-1
    out=0
    for j in range(2):
        all_=apply(e,r,z&mask)
        z>>=w
        ok=all_ if r[3]&1 else ((all_&fresh(r)) | apply(e,r,z&mask))
        z>>=w
        out|=(all_ | (ok<<v))<<(2*j*v)
    return out

def closes(a,e,z):
    if e[1]!=a[0]: return True  # Not a complete cyclic word.
    q=advance(e,a,z); w=width(a)
    return any((q>>((2*j+1)*w)) & bitstate(a,1,2+4*y)
               for j,y in enumerate((0,3)))

def minimize(d):
    ans={}
    for s,path in sorted(d.items(),key=lambda kv:kv[0].bit_count()):
        if not any((t&s)==t for t in ans):
            ans[s]=path
    return ans

def layer(D):
    nxt={}
    for e,dp in D.items():
        for r in succ[e]:
            dest=nxt.setdefault(r,{})
            for z,p in dp.items():
                q=advance(e,r,z)
                if q not in dest: dest[q]=p+(r,)
    return {r:minimize(d) for r,d in nxt.items()}

def sig(D): return {r:frozenset(d) for r,d in D.items()}
'''
path=os.path.join(work,"closure.py")
with open(path,"x") as f: f.write(engine)
from closure import *
import time
t0=time.monotonic()
for a in sectors(0,1):
    D={a:{start(a):(a,)}}
    prev={}
    for n in range(2,14):
        D=layer(D)
        bad=[p for e,d in D.items() for z,p in d.items() if not closes(a,e,z)]
        num=sum(map(len,D.values()))
        print("anchor mask",a[3],"length",n,"minimal profiles",num,
              "failed anchored closures",len(bad),
              "example" if bad and n>=4 else "",
              bad[0] if bad and n>=4 else "",flush=True)
        signature=tuple((s,frozenset(d)) for s,d in sorted(D.items()))
        if signature in prev:
            print("layer cycle",prev[signature],n,flush=True)
            break
        prev[signature]=n
        if num>3000 or time.monotonic()-t0>235:
            print("exploration cap",flush=True)
            break
    if time.monotonic()-t0>235: break
```
