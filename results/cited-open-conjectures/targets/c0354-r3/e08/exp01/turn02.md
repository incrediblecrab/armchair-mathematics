```python
from math import comb
from time import monotonic
from pathlib import Path
from tempfile import mkdtemp
import numpy as np

work = Path(mkdtemp(prefix="trace36-"))
print("workspace:", work, flush=True)
src = r'''
from math import comb
import numpy as np
from functools import lru_cache

def S(d,k):
    return sum(comb(d,i) for i in range(min(k,d)+1))
def I(m,t):
    d=m-(m-t)%2
    return (1<<(m-d))*S(d,(d-t)//2)
P=4305482709
pc=int.bit_count
left=sorted(range(32),key=lambda a:(pc(a),-a))
U=np.full((33,33),-1,dtype=int)
U[1:,1:]=[[(a|b).bit_count() for b in left] for a in left]
U=np.maximum.accumulate(np.maximum.accumulate(U,axis=0),axis=1)
tab={}
for k in range(27):
    for h in range(9):
        caps=tuple(min(23,max(-1,k-1-pc(t)+int(t>=8-h))) for t in range(8))
        y=sum(S(23,r) for r in caps)
        assert y not in tab or caps==tab[y]
        tab[y]=caps
Y=np.array(sorted(tab),dtype=np.int64)
A=np.array([tab[int(y)] for y in Y])
V=np.full((len(Y),len(Y)),-1,dtype=int)
for t in range(8):
    for u in range(8):
        a,b=A[:,t,None],A[None,:,u]
        V=np.maximum(V,np.where((a>=0)&(b>=0),pc(t|u)+np.minimum(23,a+b),-1))
L=np.array([[min(5,3+pc(z&w)) for w in range(32)] for z in range(32)])
R=np.array([[25-pc(z|w) for w in range(32)] for z in range(32)])
def bits(m):
    while m:
        v=m&-m
        yield v.bit_length()-1
        m^=v
def prefix(a):
    return (1<<a)-1

# x can be made increasing, y decreasing, by extending the projected
# families. Shifts on shared coordinates sort BOTH sizes in the same
# direction, preserving their separate constraints and increasing the dot
# product. For fixed decreasing y, a shift moving a one from shared to
# private left never loses weight. Recompressing the five private bits
# preserves each trace size and 2-intersection (paper Lemma 2.11).
# Iterate: a nontrivial shared->private shift strictly decreases the sum
# of shared sizes over members; within-shared shifts break remaining ties.
def leftgraph():
    idx={a:i for i,a in enumerate(left)}
    @lru_cache(None)
    def close(z,j):
        a=left[j]
        children=[]
        if j: children.append((z,j-1))
        for i in range(5):
            if not (z>>i)&1:
                children.append((z|1<<i,j))
                continue
            for b in bits(a):
                children.append((z^(1<<i),idx[a^(1<<b)]))
            for h in range(i):
                if not (z>>h)&1:
                    children.append((z^(1<<i)^(1<<h),j))
        out=1<<(32*z+j)
        for t in children: out|=close(*t)
        return out
    closures=[close(z,j) for z in range(32) for j in range(32)]
    partner=np.array([(U<=b).sum(axis=1)-1 for b in range(6)])
    raw=[]
    for z in range(32):
        for j in range(32):
            mask=0
            for w in range(32):
                mask|=(prefix(32)^prefix(int(partner[L[z,w],j+1])))<<(32*w)
            raw.append(mask)
    conflict=[]
    for c in closures:
        mask=0
        for u in bits(c): mask|=raw[u]
        conflict.append(mask)
    ok=[i for i in range(1024) if not conflict[i]&closures[i]]
    bad={i:sum(1<<j for j in ok if conflict[i]&closures[j]) for i in ok}
    groups={}
    for i in ok: groups.setdefault(bad[i],[]).append(i)
    groups=list(groups.values())
    edges=[sum(1<<j for j,g in enumerate(groups) if bad[f[0]]>>g[0]&1) for f in groups]
    vs=[sum(1<<i for i in g) for g in groups]
    return edges,vs

def xprofile(mask):
    return [pc((mask>>(32*z))&prefix(32)) for z in range(32)]
'''
(work/"model.py").write_text(src)
exec(src)
edges, vs=leftgraph()
weights=[pc(v) for v in vs]
N=len(vs)
allv=(1<<N)-1
threshold=P*32//I(31,6)+1
print("necessary left total by Harris:",
      threshold,"of at most",I(10,2),"; self-compatible increments, twin classes, conflict edges:",
      sum(weights),N,sum(map(pc,edges))//2,flush=True)

# Enumerate maximal compatible left profiles (Bron-Kerbosch on the
# compatibility graph). Filter by a necessary strict-improvement total.
# Each maximal clique contains the full closure of every selected level.
compat=[allv^(edges[i]|(1<<i)) for i in range(N)]
free=sum(1<<i for i in range(N) if not edges[i])
def maskraw(m):
    r=0
    for i in bits(m): r|=vs[i]
    return r
start=monotonic()
calls=leaves=0
rows=[]
limit=False
def visit(Pc,X,raw,total):
    global calls,leaves,limit
    calls+=1
    if calls%4096==0 and monotonic()-start>145: limit=True
    if limit: return
    if not Pc:
        if not X and total>=threshold:
            leaves+=1
            row=xprofile(raw)
            assert all((raw>>(32*z))&prefix(32)==prefix(row[z]) for z in range(32))
            rows.append(row)
        return
    ub=total+sum(weights[i] for i in bits(Pc))
    if ub<threshold: return
    # Greedy partition into conflict cliques gives a stronger integer bound.
    r=Pc
    while r and ub>=threshold:
        i=(r&-r).bit_length()-1
        r^=1<<i
        n=edges[i]&r
        mw=weights[i]
        while n:
            j=(n&-n).bit_length()-1
            r^=1<<j
            ub-=min(mw,weights[j]); mw=max(mw,weights[j])
            n&=edges[j]
    if ub<threshold: return
    # Choose the pivot with the fewest candidate branches.
    px=Pc|X
    pivot=min(bits(px),key=lambda i:pc(Pc&~compat[i]))
    for i in bits(Pc&~compat[pivot]):
        b=1<<i
        visit(Pc&compat[i],X&compat[i],raw|vs[i],total+weights[i])
        if limit: return
        Pc^=b
        X|=b
        if not Pc: break
raw=maskraw(free)
visit(allv^free,0,raw,pc(raw))
rows=np.array(rows,dtype=np.uint8).reshape((-1,32))
np.save(work/"left.npy",rows)
print("left enumeration complete:",not limit,"nodes",calls,"qualified maximal profiles",leaves,
      "sec",round(monotonic()-start,2),flush=True)
if len(rows):
    v,c=np.unique(rows.sum(axis=1),return_counts=True)
    print("left-total histogram:",list(zip(v.tolist(),c.tolist())))
    print("first maximal profile:",rows[0].tolist())
```
