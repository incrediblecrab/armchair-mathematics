```python
from pathlib import Path
import sys, shutil, importlib.util
p=Path("/home/runner/work/_temp/w/bipyramid-lqwngtpk/bip.py")
sys.path.insert(0,str(p.parent))
from bip import *
print("Polyhedral tools:", {s:shutil.which(s) for s in ("lrs","cddexec","normaliz","g++","qhull")})
print("Modules:", {s:bool(importlib.util.find_spec(s)) for s in ("cdd","ppl","z3","highspy","numba","pysat")})

# For an inductive step k-1 -> k, add two complementary branch columns.
# This costs 2 exactly on the edges of a conflict mask B. Determine all
# inclusion-minimal choices, including non-minimum-cardinality choices.
cuts={sum(1<<i for i,(u,v) in enumerate(E) if ((m>>u)^(m>>v))&1) for m in range(64)}
assert len(cuts)==64
def minconf(o):
    bs=sorted((o^c for c in cuts),key=int.bit_count)
    return [b for i,b in enumerate(bs) if not any((d&b)==d for d in bs[:i])]
print("minimal-conflict counts by (#signed classes, max #options):")
classes={min(o^c for c in cuts) for o in range(32768)}
hist=Counter((min(x.bit_count() for x in B),len(B)) for o in classes for B in [minconf(o)])
for tau in range(6):
    vals=[(n,t) for (a,n),t in hist.items() if a==tau]
    if vals: print(tau,sum(t for n,t in vals),min(n for n,t in vals),max(n for n,t in vals))

# k=3 filter: a short-cycle branching search need only check the endpoint
# problem at odd girth >=9. Try both a C7 map and the inductive lift above.
def c7tab():
    n=7**5
    R=np.indices((7,)*5,dtype=np.int16).reshape(5,-1)
    V=np.empty((7,4*n),dtype=np.int16)
    V[:5]=np.tile(R,4); V[5]=0; V[6]=np.repeat(np.arange(4),n)
    full=(1<<(4*n))-1
    T=[]
    for i,(u,v) in enumerate(E):
        diff=(V[u]-V[v])%7
        T.append([0]+[int.from_bytes(np.packbits(np.isin(diff,[z%7 for z in range(-l,l+1,2)]),bitorder="little").tobytes(),"little") if l<6 else full for l in range(1,8)])
    return full,T

def probe3(count=60):
    full,T=c7tab(); stats=Counter(); ex={}
    for o,mult in REPS[:count]:
        B=minconf(o)
        base=tuple(1 if o>>i&1 else 2 for i in range(15))
        oc=[(tuple(bits(c)),c) for c in C if (c&o).bit_count()%2]
        stack=[base];seen=set()
        while stack:
            L=stack.pop()
            if L in seen:continue
            seen.add(L);stats["states"]+=1
            g,c=min(((sum(L[i] for i in I),c) for I,c in oc),default=(100,0))
            if g>=7:
                z=full
                for i in sorted(range(15),key=L.__getitem__):
                    z &= T[i][L[i]]
                    if not z:break
                if z:
                    stats["C7"]+=1; continue
            if g<9:
                for i in bits(c):
                    assert L[i]+2<=6+(o>>i&1)
                    stack.append(L[:i]+(L[i]+2,)+L[i+1:])
                continue
            slack=[(c,sum(L[i] for i in I)-7) for I,c in oc]
            raised=sum(1<<i for i in range(15) if L[i]>=base[i]+2)
            if any(not (b&~raised) and all(2*(c&b).bit_count()<=v for c,v in slack) for b in B):
                stats["lift2"]+=1; continue
            ex.setdefault(o,L);stats["needs_palette_test"]+=1
            # This example suffices for the pilot; no feasibility inference here.
            break
    print("k=3 pilot",count,"orbits",dict(stats),"first residuals",list(ex.items())[:4])
t=time.monotonic()
probe3(30)
print("seconds",round(time.monotonic()-t,2))
```
