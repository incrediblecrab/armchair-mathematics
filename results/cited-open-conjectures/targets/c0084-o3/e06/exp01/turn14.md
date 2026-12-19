```python
import ctypes as C
import ctypes.util
import multiprocessing as mp
import time
from collections import Counter
from functools import lru_cache
from itertools import product
import numpy as np

# Audit the only extrapolation in the UNSAT result: check, over unbounded
# integer parameters, that each proposed polygon is exactly the union of
# the preceding polygon translated by the six fundamental-orbit vectors.
E=(1,0,0,1,0,0)
S=((1,0,-3,-1,0,1),(-1,0,3,1,0,0),(1,1,0,-1,0,0))
R=((1,0),(0,1),(1,1),(2,1),(3,1),(3,2))
N=R+tuple((-p,-q) for p,q in R)
def mul(g,h):
    a,b,c,d,p,q=g; A,B,C,D,P,Q=h
    return (a*A+b*C,a*B+b*D,c*A+d*C,c*B+d*D,a*P+b*Q+p,c*P+d*Q+q)
def tr(p,q): return (1,0,0,1,p,q)
F=[E]
for f in F:
    for s in S[1:]:
        h=mul(f,s)
        if h not in F: F.append(h)
fi={f[:4]:k for k,f in enumerate(F)}
orbit=[sorted({(f[i],f[i+2]) for f in F}) for i in (0,1)]
support=[[max(a*p+b*q for p,q in V) for a,b in N] for V in orbit]

seeds={}
for A,B in product(range(4),repeat=2):
    for f,g in product(F,repeat=2):
        if min(12*A+sum(g[:2]),12*B+sum(g[2:4]))<=0: continue
        w=mul(f,mul(tr(A,B),g))
        assert w not in seeds
        seeds[w]=(A==3,B==3)
assert len(seeds)==1740
G=[E]; ids={E:0}; ll=[0]; parents=[None]
for u,g in enumerate(G):
    if ll[u]==54: break
    for j,s in enumerate(S):
        h=mul(g,s)
        if h not in ids:
            ids[h]=len(G); G.append(h); ll.append(ll[u]+1); parents.append((u,j))
right=[[ids.get(mul(g,s),-1) for s in S] for g in G]
# Independent seed supports: append or skip the final letter, including
# nonreduced subwords. Compute interval bitsets by the same alternatives.
pre=np.zeros((3,12),dtype=int)
shift=np.zeros((3,12,12),dtype=int)
for j,s in enumerate(S):
    for k,f in enumerate(F):
        h=mul(f,s); m=fi[h[:4]]
        pre[j,m]=k
        shift[j,m]=[a*h[4]+b*h[5] for a,b in N]
missing=-30000
H=np.full((len(G),12,12),missing,dtype=int); H[0,0]=0
bits=[1]
for v,(u,j) in enumerate(parents[1:],1):
    old=H[u,pre[j]]
    H[v]=np.maximum(H[u],np.where(old==missing,missing,old+shift[j]))
    tail=mask=bits[u]
    while tail:
        b=tail&-tail; k=right[b.bit_length()-1][j]
        assert k>=0
        mask|=1<<k; tail^=b
    bits.append(mask)

perm=[tuple(N.index((a*f[0]+b*f[2],a*f[1]+b*f[3])) for a,b in N) for f in F]
@lru_cache(None)
def canonical(row):
    # Both update orbits are Weyl invariant. Translation by an integral
    # vector preserves the identity, so normalize two coordinate supports.
    forms=[]
    for pi in perm:
        z=[row[i] for i in pi]
        forms.append(tuple(h-a*z[0]-b*z[1] for h,(a,b) in zip(z,N)))
    return min(forms)

updates=Counter(); incidences=0
for g,flags in seeds.items():
    i=ids[g]; count=0
    for row in H[i].tolist():
        if row[0]==missing:
            assert not any(flags) and all(h==missing for h in row)
            continue
        for p in range(-row[6],row[0]+1):
            lo=max(-((h-a*p)//(-b)) for (a,b),h in zip(N,row) if b<0)
            hi=min((h-a*p)//b for (a,b),h in zip(N,row) if b>0)
            count+=max(0,hi-lo+1)
        if any(flags):
            can=canonical(tuple(row))
            for axis in (0,1):
                if flags[axis]: updates[flags,axis,can]+=1
    assert count==bits[i].bit_count()
    incidences+=count
print("exact seed polygons:",len(seeds),"incidences:",incidences,
      "raw update identities:",sum(updates.values()),"inequivalent:",len(updates),flush=True)

def audit():
    start=time.monotonic()
    P=C.c_void_p; lib=C.CDLL(ctypes.util.find_library("isl"))
    def bind(name,typ,*arg):
        f=getattr(lib,"isl_"+name); f.restype=typ; f.argtypes=list(arg); return f
    alloc=bind("ctx_alloc",P); ctx=alloc()
    read=bind("set_read_from_str",P,P,C.c_char_p)
    diff=bind("set_subtract",P,P,P); coal=bind("set_coalesce",P,P)
    empty=bind("set_is_empty",C.c_int,P); release=bind("set_free",P,P)
    def parse(expr):
        r=read(ctx,("{ [a,b,p,q] : "+expr+" }").encode())
        if not r: raise ValueError(expr)
        return r
    def terms(*parts): return "+".join(f"{n}*{var}" for n,var in parts if n) or "0"
    done=weight=0
    for (flags,j,row),mult in sorted(updates.items()):
        domain=[f"{v}>={int(k==j)}" if flags[k] else f"{v}=0"
                for k,v in enumerate("ab")]
        forms=[terms((c,"p"),(d,"q"),(-support[0][i],"a"),(-support[1][i],"b"))
               for i,(c,d) in enumerate(N)]
        remaining=parse(" and ".join(domain+[f"{s}<={h}" for s,h in zip(forms,row)]))
        for p,q in orbit[j]:
            # Translated predecessor is contained in the successor because
            # each normal evaluates on this vertex at most its support.
            delta=[support[j][i]-c*p-d*q for i,(c,d) in enumerate(N)]
            assert min(delta)>=0
            extra=[f"{s}<={h-d}" for s,h,d in zip(forms,row,delta) if d]
            remaining=diff(remaining,parse(" and ".join(extra) if extra else "true"))
            if not remaining: raise RuntimeError("subtract")
            remaining=coal(remaining)
            if not remaining: raise RuntimeError("coalesce")
            r=empty(remaining)
            if r<0: raise RuntimeError("is_empty")
            if r: break
        if not r:
            sample=bind("set_sample_point",P,P)(remaining)
            text=bind("point_to_str",C.c_char_p,P)(sample)
            raise AssertionError(("uncovered lattice point",flags,j,row,text))
        release(remaining); done+=1; weight+=mult
        if done%200==0: print("UNSAT updates",done,weight,flush=True)
    bind("ctx_free",None,P)(ctx)
    print("ALL unbounded polygon-update differences EMPTY:",done,
          "classes covering",weight,"identities; seconds",round(time.monotonic()-start,2),flush=True)

p=mp.Process(target=audit); p.start(); p.join(250)
if p.is_alive():
    p.terminate(); p.join(); print("update audit timed out; only completed prefixes count")
else: print("worker exit",p.exitcode)
```
