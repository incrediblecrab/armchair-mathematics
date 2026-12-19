```python
from pathlib import Path
import tempfile, sys, time
work = Path(tempfile.mkdtemp(prefix="a5p6_"))
print("workspace", work, flush=True)
(work / "core.py").write_text(r'''
from itertools import permutations, combinations, combinations_with_replacement
from collections import Counter
import numpy as np

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def prod(p,q): return tuple(p[t] for t in q)
def inv(p): return tuple(p.index(t) for t in range(5))
P = list(permutations(range(5)))
G = [p for p in P if sum(x>y for x,y in combinations(p,2))%2 == 0]
ix = {p:i for i,p in enumerate(G)}
M = [[ix[prod(p,q)] for q in G] for p in G]
I = [r.index(0) for r in M]
old = sorted({tuple(sorted({i,I[i]})) for i in range(1,60)})
pairs = sorted(old,key=lambda z:(len(z),z))
var = {v:j for j,z in enumerate(pairs) for v in z}
typ = [[var.get(M[I[i]][j],-1) for j in range(60)] for i in range(60)]
TB = [[0 if j<0 else 1<<j for j in row] for row in typ]
aut = [tuple(var[ix[prod(prod(p,G[z[0]]),inv(p))]] for z in pairs) for p in P]
U=(1<<37)-1
F=(1<<60)-1
IV=(1<<15)-1
assert len(set(aut))==120 and sum(len(z)==1 for z in pairs)==15
def image(m,a): return sum(1<<a[j] for j in bits(m))
def maskold(m): return sum(1<<old.index(pairs[j]) for j in bits(m))
def orbitreps():
    todo=set(range(1<<15))
    ans=[]
    while todo:
        m=min(todo)
        o={image(m,a) for a in aut}
        todo-=o
        ans.append((m,len(o)))
    return sorted(ans,key=lambda x:(x[0].bit_count(),x[0]))
REPS=orbitreps()
rows = [[sum(1<<M[v][g] for g in z) for v in range(60)] for z in pairs]
def graph(m):
    A=[0]*60
    for j in bits(m): A=[x|y for x,y in zip(A,rows[j])]
    return A,[x|1<<i for i,x in enumerate(A)]
def paths(A,N,k=6):
    def go(t,allowed):
        choices=A[t[-1]] & allowed
        rest=allowed & ~N[t[-1]]
        for w in bits(choices):
            s=t+(w,)
            if len(s)==k: yield s
            else: yield from go(s,rest)
    yield from go((0,),F^1)
def clause(t):
    e=d=0
    for j in range(1,len(t)):
        e |= TB[t[j-1]][t[j]]
        for i in range(j-1): d |= TB[t[i]][t[j]]
    assert not e&d
    return e,d

def maxsub():
    groups={frozenset([0])}
    todo=list(groups)
    while todo:
        H=todo.pop()
        for x in range(1,60):
            if x in H: continue
            gens=tuple(H)+(x,)
            seen=set(H); q=list(H)
            while q:
                v=q.pop()
                for s in gens:
                    w=M[v][s]
                    if w not in seen: seen.add(w); q.append(w)
            K=frozenset(seen)
            if K not in groups: groups.add(K); todo.append(K)
    sub=[h for h in groups if len(h)<60]
    return [sum(1<<j for j,z in enumerate(pairs) if z[0] not in H)
            for H in sub if not any(H<K for K in sub)]
GEN=maxsub()
def tri_reps():
    out=set()
    for i,j in combinations(range(1,60),2):
        t=(0,i,j)
        out.add(min(tuple(sorted(M[I[g]][x] for x in t)) for g in t))
    return sorted(out)
TRI=tri_reps()
WIT=[[TB[a][r]|TB[b][r]|TB[c][r] for r in range(60) if r not in (a,b,c)]
     for a,b,c in TRI]

def game(N):
    n=np.asarray(N,dtype=np.uint64)
    s=np.uint64(F) ^ (n[:,None,None]|n[None,:,None]|n[None,None,:])
    steps=[list(bits(b)) for b in N]
    lut=np.zeros((8,256),dtype=np.uint64)
    for k in range(8):
        for x in range(1,256):
            i=8*k+(x&-x).bit_length()-1
            lut[k,x]=lut[k,x&(x-1)] | (n[i] if i<60 else np.uint64(0))
    tri=tuple(np.array(list(combinations_with_replacement(range(60),3))).T)
    hist=[]
    while True:
        masks=s[tri].tolist()
        hist.append((sum(x.bit_count() for x in masks),sum(bool(x) for x in masks)))
        reply=np.zeros_like(s)
        for k in range(8):
            reply |= lut[k,((s>>(8*k))&255).astype(np.uint8)]
        for axis in range(3):
            src=np.moveaxis(reply,axis,0); dst=np.empty_like(src)
            for i,ns in enumerate(steps): dst[i]=np.bitwise_and.reduce(src[ns],axis=0)
            reply=np.moveaxis(dst,0,axis)
        nxt=s & reply
        if np.array_equal(nxt,s): return hist, Counter(x.bit_count() for x in masks)
        s=nxt
''')
sys.path.insert(0,str(work))
from core import *

print("involution mask orbit counts by weight", sorted(Counter(m.bit_count() for m,_ in REPS).items()))
print("maximal subgroups",len(GEN),"translation orbits of distinct triples",len(TRI),flush=True)

# Seed constraints: choose actual rooted paths, never forbid a mask solely
# by resemblance to a previously rejected graph.
Echunks=[]; Dchunks=[]
for size in (1,2,3):
    remain={sum(1<<j for j in t) for t in combinations(range(37),size)}
    ns=orig=0
    while remain:
        m=min(remain)
        remain.difference_update(image(m,a) for a in aut)
        A,N=graph(m)
        ds=set()
        for t in paths(A,N):
            e,d=clause(t)
            if e==m: ds.add(d)
        # Prefer clauses with few variables still free once involutions are fixed.
        ds=sorted(ds,key=lambda d:((d>>15).bit_count(),d.bit_count(),d))
        ds=ds[:(100 if size<3 else 32)]
        if not ds: continue
        ns+=1; orig+=len(ds)
        # Expand under simultaneous relabelling of all five symbols.
        obs={(image(m,a),image(d,a)) for a in aut for d in ds}
        arr=np.array(sorted(obs),dtype=np.uint64)
        Echunks.append(arr[:,0].copy()); Dchunks.append(arr[:,1].copy())
    print("seed support size",size,"support orbits contributing",ns,"representative paths selected",orig,flush=True)
E=np.concatenate(Echunks); D=np.concatenate(Dchunks)
np.savez(work/"seeds.npz",E=E,D=D)
print("distinct exact P6 clauses",len(E),"workspace",work)
```
