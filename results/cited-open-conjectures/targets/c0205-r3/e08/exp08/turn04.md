```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
import networkx as nx
import numpy as np

g = nx.from_graph6_bytes(b"KHaKAD@CH_`o")
edges = sorted(tuple(sorted(e)) for e in g.edges())
V = range(18)
F = (1 << 18) - 1
rows = tuple(sum(1 << j for j in V if i != j and set(edges[i]) & set(edges[j])) for i in V)
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b
def permcol(x,ss):
    for a,b in ss:
        z = ((x>>a)^(x>>b))&1
        x = x^(z<<a)^(z<<b)
    return x
def matching(masks, need):
    mates={}
    def aug(i,seen):
        for v in bits(masks[i]):
            if v in seen: continue
            seen.add(v)
            if v not in mates or aug(mates[v],seen):
                mates[v]=i
                return True
        return False
    return any(aug(i,set()) and len(mates)==need for i in range(len(masks)))

ix = {e:i for i,e in enumerate(edges)}
autos = [tuple(ix[tuple(sorted((p[u],p[v])))] for u,v in edges)
         for p in nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
swaps = [s for s in combinations(V,2) if not rows[s[0]]>>s[1]&1]
todo = {(s,t) for s,t in combinations(swaps,2) if len(set(s+t))==4}
U = np.arange(F+1,dtype=np.int32)
pc = np.array([i.bit_count() for i in range(F+1)],dtype=np.int8)
un = np.zeros_like(U)
once = np.zeros_like(U)
for u,r in enumerate(rows):
    a=1<<u
    un[a:2*a]=un[:a]|r
    once[a:2*a]=(once[:a]&~r)|(r&~un[:a])
T0=U[pc==9]
tf=[((T0>>i)&1).astype(np.int8) for i in V]
nt=[pc[T0&r] for r in rows]
q0=sum(x*(1-t) for x,t in zip(nt,tf))
sel=(pc>=2)&(pc<=13)&(pc[un&~U]<=6)
us,bs,os=U[sel],un[sel],once[sel]

P=np.array(list(permutations(range(9))),dtype=np.uint8)
N=len(P)
ALL=(1<<N)-1
def pack(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def unpack(m):
    return np.unpackbits(np.frombuffer(m.to_bytes((N+7)//8,"little"),dtype=np.uint8),
                         bitorder="little")[:N]
cell=[[pack(P[:,i]==j) for j in range(9)] for i in range(9)]
def proj(m,vs):
    return sum(1<<j for j,v in enumerate(vs) if m>>v&1)
def extend(u,must,forbid):
    for extra in combinations(bits(F & ~(u|must|forbid)),3-must.bit_count()):
        yield F ^ (u|must|sum(1<<x for x in extra))

stats=Counter()
stages=Counter()
hist=Counter()
best=None
while todo:
    ss=min(todo)
    orb={tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in ss)) for p in autos}
    todo-=orb
    w=len(orb)
    q=q0.copy()
    for a,b in ss: q+=(nt[a]-nt[b])*(tf[a]-tf[b])
    ts=T0[q<=8]
    if not len(ts): continue
    C=tuple(permcol(r,ss) for r in rows)
    bd=permcol(bs,ss)&~us
    sel2=pc[bd]<=4
    left,bd=us[sel2],bd[sel2]
    unique=permcol(os[sel2],ss)&bd
    plaus=[0]*18
    for v in V:
        m=int(np.bitwise_or.reduce(left[((unique>>v)&1)!=0],initial=0))
        for u in bits(m):
            if C[u]>>v&1: plaus[u] |= 1<<v
    for u in V:
        bad=C[u]&~plaus[u]
        if bad: ts=ts[((ts>>u&1)==0)|((ts&bad)==bad)]
    reverse_ok=[int(T) for T in ts if matching([C[v]&int(T) for v in bits(F^int(T))],4)]
    if not reverse_ok: continue

    incoming=[sum(1<<u for u in V if C[u]>>v&1) for v in V]
    zero=[]
    one=defaultdict(list)
    for u,b,ys in zip(map(int,left),map(int,bd),map(int,unique)):
        if b.bit_count()<=3: zero.extend((u,r) for r in extend(u,b,0))
        for y in bits(ys):
            xmask=u&incoming[y]
            assert xmask.bit_count()==1
            arc=(xmask.bit_length()-1,y)
            one[arc].extend((u,r) for r in extend(u,b^(1<<y),1<<y))
    for T in reverse_ok:
        H=F^T
        A=list(bits(T)); B=list(bits(H))
        Z={(proj(u,A),proj(r,B)) for u,r in zero}
        erows=[0]*9
        for l,r in Z:
            for i in bits(l): erows[i]|=r
        if not matching(erows,9): continue
        stats["orientations"]+=w
        stats["orientation_reps"]+=1
        eligible=np.ones(N,dtype=bool)
        for i,r in enumerate(erows): eligible &= ((r>>P[:,i].astype(np.int32))&1)!=0
        ids=np.flatnonzero(eligible)
        stats["eligible_PM"]+=w*len(ids)
        heavy=[(i,j) for i,x in enumerate(A) for j,y in enumerate(B) if C[x]>>y&1]
        # Contract the nine added matching edges; detect cycles among the remaining edges.
        labels=np.tile(np.arange(9,dtype=np.uint8),(len(ids),1))
        ok=np.ones(len(ids),dtype=bool)
        index=np.arange(len(ids))
        for i,j in heavy:
            a=labels[index,P[ids,i]]
            b=labels[:,j].copy()
            ok &= a!=b
            labels=np.where(labels==a[:,None],b[:,None],labels)
        forest=np.zeros(N,dtype=bool)
        forest[ids[ok]]=True
        active=pack(forest)
        if not active: continue
        stats["forest_PM"]+=w*active.bit_count()
        stages["forest_orientations"]+=w

        cache={}
        def avoid(l,r):
            if not l or not r: return ALL
            key=(l,r)
            if key not in cache:
                i=(l&-l).bit_length()-1
                val=avoid(l^(1<<i),r)
                for j in bits(r): val &= ~cell[i][j]
                cache[key]=val
            return cache[key]
        for l,r in Z: active &= ~avoid(l,r)
        if not active: continue
        stats["strong_forest_PM"]+=w*active.bit_count()
        stages["strong_forest_orientations"]+=w
        newcrit=[0]*9
        for l,r in Z:
            for i in bits(l):
                newcrit[i]|=avoid(l^(1<<i),r)&~avoid(1<<i,r)
        oldcrit=[]
        for i,j in heavy:
            v=0
            for l,r in {(proj(u,A),proj(z,B)) for u,z in one[A[i],B[j]]}:
                v |= avoid(l,r)
            oldcrit.append(v)
        allnew=active
        for v in newcrit: allnew &= v
        allold=active
        for v in oldcrit: allold &= v
        stats["all_added_critical"]+=w*allnew.bit_count()
        stats["all_original_heavy_critical"]+=w*allold.bit_count()
        stats["minimal"]+=w*(allnew&allold).bit_count()
        miss=np.zeros(N,dtype=np.uint8)
        for v in newcrit+oldcrit: miss+=unpack(ALL^v)
        valid=unpack(active).astype(bool)
        for d,c in enumerate(np.bincount(miss[valid])):
            if c: hist[d]+=w*int(c)
        d=int(miss[valid].min())
        if best is None or d<best[0]:
            j=int(np.flatnonzero(valid&(miss==d))[0])
            M=[(A[i],B[int(P[j,i])]) for i in range(9)]
            D=list(C)
            for x,y in M: D[x]|=1<<y
            best=(d,ss,T,M,D)
assert stats["orientation_reps"]==70 and stats["orientations"]==408
print("weighted counts",dict(stats),dict(stages),"removable histogram",sorted(hist.items()),flush=True)
print("best (removable, swaps, tails, added, row masks)",best,flush=True)
if best:
    d,ss,T,M,D=best
    sets=[sum(1<<v for v in s) for t in range(4) for s in combinations(V,t)]
    def reach(x,live,rows):
        seen=0; todo=1<<x
        while todo:
            b=todo&-todo
            todo^=b
            seen|=b
            todo|=rows[b.bit_length()-1]&live&~seen
        return seen
    def rev(rows):
        return [sum(1<<u for u in V if rows[u]>>v&1) for v in V]
    R=rev(D)
    good=0
    for s in sets:
        live=F^s
        x=(live&-live).bit_length()-1
        good+=reach(x,live,D)==live==reach(x,live,R)
    witnesses={}; removable=[]
    for x in bits(T):
        for y in bits(D[x]&(F^T)):
            H=list(D); H[x]^=1<<y
            for s in sets:
                if s&((1<<x)|(1<<y)): continue
                u=reach(x,F^s,H)
                if not u>>y&1:
                    witnesses[x,y]=(s,u)
                    break
            else: removable.append((x,y))
    assert good==988 and len(removable)==d
    print("independent deletion check",good,"heavy witnesses (S,U masks)",witnesses,
          "removable",removable)
    if removable:
        from networkx.algorithms.connectivity import local_node_connectivity
        x,y=removable[0]
        G=nx.DiGraph()
        G.add_edges_from((a,b) for a in V for b in bits(D[a]) if (a,b)!=(x,y))
        print("bypasses for", (x,y),list(nx.node_disjoint_paths(G,x,y)))
```
