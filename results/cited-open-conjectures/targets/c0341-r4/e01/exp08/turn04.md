```python
from itertools import product
from time import monotonic
from collections import Counter
import numpy as np

# Try to certify whole intervals of circumferences, without enumerating cycles
# one by one. A C5 coloring is a (5:2) certificate: i -> {2i,2i+1} mod 5.
# The cuts here carry six C5 labels, not six independent-set bits.
start = monotonic()
K = 5**6
powers = 5**np.arange(5,-1,-1)
def bit(a,r): return (a>>r)&1
succ = [[] for _ in range(64)]
pred = [[] for _ in range(64)]
for a,b in product(range(64),repeat=2):
    if all(bit(b,r)-bit(b,r+1)-bit(a,r)+bit(a,r+1)!=-1 for r in range(5)):
        succ[a].append(b)
        pred[b].append(a)

# Each column is a path, with right port r at position 2r+bit(a,r).
D = np.array(list(product((-1,1),repeat=11)),dtype=np.int16)
D = np.column_stack((np.zeros(len(D),dtype=np.int16),D.cumsum(axis=1)))
D = np.concatenate([(D+c)%5 for c in range(5)])
L,R=[],[]
for a in range(64):
    ix = np.array([2*r+bit(a,r) for r in range(6)])
    R.append((D[:,ix]@powers).astype(np.int32))
    L.append((D[:,ix^1]@powers).astype(np.int32))
def expand(v):
    v = v.reshape((5,)*6)
    for r in range(6): v = np.roll(v,1,r) | np.roll(v,-1,r)
    return v.ravel()
def project(a, left):
    out = np.zeros(K,dtype=bool)
    out[R[a][left[L[a]]]]=True
    return out
def backwards(a, right):
    left=np.zeros(K,dtype=bool)
    left[L[a][right[R[a]]]]=True
    return expand(left)
def pack(v):
    return int.from_bytes(np.packbits(v,bitorder='little').tobytes(),'little')
def unpack(z):
    return np.unpackbits(np.frombuffer(z.to_bytes((K+7)//8,'little'),np.uint8),
                         bitorder='little')[:K].view(bool)
def numbers(v):
    return min(map(np.count_nonzero,v)),max(map(np.count_nonzero,v)),sum(map(np.count_nonzero,v))
full=[project(a,np.ones(K,dtype=bool)) for a in range(64)]

# Find the greatest sets of cut states that can be extended in either direction
# for every next legal type. This is just an anchor-selection heuristic.
core=[x.copy() for x in full]
for step in range(100):
    prev=[backwards(b,core[b]) for b in range(64)]
    nxt=[expand(s) for s in core]
    new=[]
    for a in range(64):
        v=core[a].copy()
        for b in succ[a]: v &= prev[b]
        for c in pred[a]: v &= project(a,nxt[c])
        new.append(v)
    print("two-sided core iteration",step+1,"min,max,total",numbers(new),flush=True)
    if all(np.array_equal(x,y) for x,y in zip(core,new)): break
    core=new
    if not any(map(np.any,core)): break

# For each type a choose a fixed right-port anchor h[a]. For each legal word
# a0,...,ad compute the reachable terminal states from h[a0]. For a fixed
# terminal type we may discard supersets without changing whether every word
# reaches its terminal anchor. No compatibility or reachability is approximated.
def anchors(path, usecore):
    out=[]
    for a in range(64):
        ix=np.array([2*r+bit(a,r) for r in range(6)])
        q=np.array(path,dtype=int)[ix]%5
        u=int(q@powers)
        if usecore and not core[a][u]:
            can=np.flatnonzero(core[a])
            digits=(can[:,None]//powers)%5
            u=int(can[np.argmin((digits!=q).sum(axis=1))])
        out.append(u)
    return out

def universal(anc,seconds):
    deadline=min(start+245,monotonic()+seconds)
    ant=[[1<<u] for u in anc]
    proved=[]
    for d in range(1,15):
        new=[set() for _ in range(64)]
        for a in range(64):
            for z in ant[a]:
                if monotonic()>deadline: return proved,"time cap at "+str(d)
                nei=expand(unpack(z))
                for b in succ[a]:
                    w=pack(project(b,nei))
                    if not w:
                        return proved,("unextendable prefix",d,a,b)
                    new[b].add(w)
        ant=[]
        for S in new:
            small=[]
            for z in sorted(S,key=int.bit_count):
                if not any((y&z)==y for y in small): small.append(z)
            ant.append(small)
        bad=sum(any(not ((z>>anc[a])&1) for z in ant[a]) for a in range(64))
        print(" distance",d,"minimal sets",sum(map(len,ant)),"bad terminal types",bad,flush=True)
        if not bad: proved.append(d)
        # All N>=7 then split into lengths from proved (in particular 7..13).
        possible={0}
        for n in range(1,14):
            if any(n-k in possible for k in proved): possible.add(n)
        if all(n in possible for n in range(7,14)): return proved,"ALL N>=7"
        if sum(map(len,ant))>9000: return proved,"frontier cap"
    return proved,"depth cap"

paths=[list(range(12)),[i%2 for i in range(12)],
       [0,1,2,1,2,3,2,3,4,3,4,5],[0,1,2,3,2,1,0,1,2,3,2,1]]
tried=set()
for usecore in (True,False):
    if usecore and not all(map(np.any,core)): continue
    for path in paths:
        if monotonic()>start+236: break
        anc=anchors(path,usecore)
        if tuple(anc) in tried: continue
        tried.add(tuple(anc))
        print("anchor path",path,"core-corrected",usecore,flush=True)
        proved,why=universal(anc,45)
        print("certified tile lengths",proved,"termination",why,flush=True)
        if proved: print("anchor base-5 integers",anc,flush=True)
        if why=="ALL N>=7": break
    else: continue
    if why=="ALL N>=7": break
```
