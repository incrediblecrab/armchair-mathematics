```python
import itertools as I, time
from collections import Counter, defaultdict
from functools import lru_cache
from operator import itemgetter
import numpy as np
import networkx as nx
from pysat.solvers import Glucose4

t0=time.monotonic()
K=range(4)
S=list(I.permutations(K,2)); idx={p:i for i,p in enumerate(S)}
pairs=list(I.combinations(range(5),2))
O=[(0,)+s for s in I.permutations(range(1,5)) if s[0]<s[-1]]
pw=np.array([12**j for j in range(5)],dtype=np.int32)
raw=np.arange(12**5,dtype=np.int32)
D0=(raw[:,None]//pw%12).astype(np.int8)
canon=raw.copy()
for f in I.permutations(K):
    remap=np.array([idx[f[a],f[b]] for a,b in S],dtype=np.int32)
    canon=np.minimum(canon,remap[D0]@pw)
rep,lookup=np.unique(canon,return_inverse=True)
N=len(rep); D=D0[rep]
own,forbid=np.array(S,dtype=np.int8)[D].transpose(2,0,1)
ids=np.array([[idx.get((a,b),-1) for b in K] for a in K],dtype=np.int32)
allow=np.array([[c for c in K if c not in t] for t in S],dtype=np.int32)
def missing(a,b,c): return b if b==c else 6-a-b-c
top=np.zeros(N+1,dtype=bool)
for p in I.product(K,repeat=5):
    if any(p[i]==p[i-1] for i in range(5)): continue
    fs=tuple(missing(p[i],p[i-1],p[(i+1)%5]) for i in range(5))
    top[:N]|=((p!=own)&(p!=forbid)&(own!=fs)).all(axis=1)
assert N==10376 and top.sum()==5880
moves=[]
for i,j in pairs:
    base=rep-D[:,i].astype(np.int32)*pw[i]-D[:,j].astype(np.int32)*pw[j]
    J=np.full((4,N+1),N,dtype=np.int16)
    for h,(r,s) in enumerate(I.product(range(2),repeat=2)):
        a=allow[D[:,i],r]; b=allow[D[:,j],s]
        g=a!=b
        x=own[g,i]; y=own[g,j]; a=a[g]; b=b[g]
        fa=np.where(x==b,x,6-a-x-b); fb=np.where(y==a,y,6-b-y-a)
        J[h,np.flatnonzero(g)]=lookup[base[g]+pw[i]*ids[a,fa]+pw[j]*ids[b,fb]]
    moves.append(J)
def pre(v,m): return v[m[0]]|v[m[1]]|v[m[2]]|v[m[3]]
B1=np.array([pre(top,j) for j in moves])
W=np.array([[pre(b,j) for b in B1] for j in moves])
base=W.copy()
for it in range(20):
    new=W.copy()
    for a,b in I.product(range(10),repeat=2):
        for d in range(10): new[a,b]&=pre(W[b,d],moves[a])
    if np.array_equal(new,W): break
    W=new
else: raise RuntimeError("no fixed point")
assert not (W&~base).any() and W.sum(axis=2).min()==10031
for a,b,c in I.product(range(10),repeat=3):
    assert not (W[a,b]&~pre(W[b,c],moves[a])).any()
print('two-rung fixed point verified in actual wire labels, minimum winning-set size',
      int(W.sum(axis=2).min()),flush=True)
# For an arbitrary seed cap, an intersection for each window suffices;
# the seed need not use the SAME interior colouring for every window.
# Each obligation tests one of 12 final pentagon orders in seed labels.
families=[]
for tab in ([top], B1, W.reshape(100,N+1)):
    goals=[]
    for o in O:
        reorder=lookup[D[:,o].astype(np.int32)@pw]
        goals.extend(a[reorder] for a in tab)
    arr=np.array(goals)
    # Identical winning sets are the same obligation.
    pack=np.unique(np.packbits(arr,axis=1,bitorder='little'),axis=0)
    arr=np.unpackbits(pack,axis=1,count=N,bitorder='little').astype(bool)
    acc=[int.from_bytes(b.tobytes(),'little') for b in np.packbits(arr.T,axis=1,bitorder='little')]
    families.append((len(arr),acc))
print('distinct obligations (length zero, one, all lengths >=2)',[k for k,_ in families],flush=True)

def kernels():
    level=[((0,0),(0,1),(1,1)),((0,1),)*3]
    yield 2,level
    for m in (4,6,8,10):
        a,b=m-2,m-1; buckets=defaultdict(list); out=[]
        def add(E):
            E=tuple(sorted((min(x,y),max(x,y)) for x,y in E))
            g=nx.MultiGraph(); g.add_edges_from(E)
            local={v:(g.number_of_edges(v,v),tuple(sorted(len(d) for d in g[v].values()))) for v in g}
            key=tuple(sorted(tuple(sorted((d,local[v]) for v,d in D.items()))
                             for _,D in nx.all_pairs_shortest_path_length(g)))
            if any(nx.is_isomorphic(g,h) for h in buckets[key]): return
            buckets[key].append(g); out.append(E)
        for E in level:
            for i,(u,v) in enumerate(E):
                R=E[:i]+E[i+1:]
                add(R+((u,a),(a,b),(a,b),(b,v)))
                add(R+((u,a),(v,a),(a,b),(b,b)))
                for j in range(i+1,len(E)):
                    x,y=E[j]
                    add(E[:i]+E[i+1:j]+E[j+1:]+((u,a),(v,a),(x,b),(y,b),(a,b)))
        level=sorted(out); yield m,level
def placements(E):
    st={}; lo=[]; ties=[]
    for i,(u,v) in enumerate(E):
        st.setdefault((u,v),i)
        other=i>st[u,v]
        if other: ties.append((i-1,i))
        lo.append(2 if u==v else int(other))
    r=5-sum(lo)
    if r<0: return
    g=nx.MultiGraph(); g.add_edges_from(E)
    perms={tuple(st[tuple(sorted((f[u],f[v])))]+i-st[u,v] for i,(u,v) in enumerate(E))
           for f in nx.algorithms.isomorphism.MultiGraphMatcher(g,g).isomorphisms_iter()}
    perms.discard(tuple(range(len(E))))
    maps=[itemgetter(*p) for p in perms]
    for extra in I.combinations_with_replacement(range(len(E)),r):
        L=lo.copy()
        for i in extra: L[i]+=1
        if any(L[i]>L[j] for i,j in ties): continue
        L=tuple(L)
        if all(L<=f(L) for f in maps): yield L
def make(m,E,L):
    A=[[] for _ in range(m+5)]; t=m
    for (u,v),d in zip(E,L):
        z=(u,*range(t,t+d),v); t+=d
        for a,b in zip(z,z[1:]): A[a].append(b); A[b].append(a)
    assert t==len(A) and all(v not in row and len(set(row))==len(row)==(3 if v<m else 2)
                             for v,row in enumerate(A))
    return A
@lru_cache(None)
def triples(k):
    return tuple(I.permutations(range(k),3))+tuple((c,c,c) for c in range(k))
def cnf(A,k):
    F=[]
    for v,row in enumerate(A):
        X=list(range(k*v+1,k*(v+1)+1))
        F.append(X); F.extend((-a,-b) for a,b in I.combinations(X,2))
        for w in row:
            if w>v: F.extend((-a,-(a+k*(w-v))) for a in X)
        if len(row)==3:
            u,w,z=[1+k*b for b in row]
            F.extend((-u-a,-w-b,-z-c) for a,b,c in triples(k))
    # Palette symmetry only.
    F.append((1,)); F.append((2+k*A[0][0],))
    return F
def check(A,tag,stats,examples):
    n=len(A); ports=list(range(n-5,n))
    need=[(1<<l)-1 for l,_ in families]
    checked=0; complete=False
    near=sorted({w for v in ports for w in [v,*A[v]]})
    with Glucose4(bootstrap_with=cnf(A,4)) as s:
        while any(need) and s.solve():
            m=s.get_model()
            c=[next(d for d in K if m[4*v+d]>0) for v in range(n)]
            assert all(c[v] not in {c[w] for w in row} and (len(row)==2 or len({c[w] for w in row})==2)
                       for v,row in enumerate(A))
            q=int(lookup[sum(12**j*idx[c[v],missing(c[v],c[A[v][0]],c[A[v][1]])] for j,v in enumerate(ports))])
            for i,(_,acc) in enumerate(families):
                need[i]&=~acc[q]
            checked+=1
            if any(need):
                # If only a few obligations remain, force a different colour
                # assignment on the entire seed-side boundary neighbourhood.
                s.add_clause([-(1+4*v+c[v]) for v in near])
        complete=not any(need)
    if not checked:
        with Glucose4(bootstrap_with=cnf(A,5)) as s: five=s.solve()
        key='open four empty; open five '+str(five)
    else:
        key=tuple(h.bit_count() for h in need)
    stats[key]+=1; stats['models']+=checked
    if key!=(0,0,0) and key not in examples:
        examples[key]=tag

def dolvl(m,es):
    stats=Counter(); ex={}; num=0; last=None; full=True
    for j,E in enumerate(es):
        if time.monotonic()-t0>235:
            full=False; break
        for L in placements(E):
            check(make(m,E,L),(j,E,L),stats,ex); num+=1
        last=j
    models=stats.pop('models',0)
    print('seed order',m+5,'complete?',full,'last complete kernel',last,'seed types',num,
          'checked partial four-colourings',models,'histogram of numbers of missed obligations',
          sorted(stats.items(),key=str),'elapsed',round(time.monotonic()-t0,1),flush=True)
    if ex:
        print('first noncover examples',list(ex.items())[:5],flush=True)
    return full

stats=Counter()
check([[(v+1)%5,(v-1)%5] for v in range(5)],('cycle',),stats,{})
print('cycle seed',dict(stats),flush=True)
for m,es in kernels():
    if not dolvl(m,es): break
```
