```python
import itertools as it
import time
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver

start=time.monotonic()
L=nx.from_graph6_bytes(b"QhfBKWFAWD`B?bA@b?GCFK_Nw??")
ok,E=nx.check_planarity(L)
assert ok and len(L)==18
seen=set()
ori=[tuple(E.traverse_face(a,b,seen)) for a in E for b in E[a] if (a,b) not in seen]
F=tuple(sorted(tuple(sorted(f)) for f in ori))
f=next(f for f in ori if tuple(sorted(f))==F[0])
if f[(f.index(min(f))+1)%3]!=F[0][1]: ori=[f[::-1] for f in ori]
turn={(f[i],f[(i+1)%3]):(f[(i+2)%3],F.index(tuple(sorted(f)))) for f in ori for i in range(3)}
autos=list(nx.isomorphism.GraphMatcher(L,L).isomorphisms_iter())
adj=[sorted(L[v]) for v in range(18)]
wedges={}
for v in L:
    for a,b in it.permutations(adj[v],2):
        q=a
        repl=[]
        while q!=b:
            q,j=turn[v,q]
            repl.append((j,F[j].index(v)))
        wedges[a,v,b]=tuple(repl)

def paths6():
    def grow(p):
        if len(p)==7:
            if all(p<=min(q,q[::-1]) for m in autos for q in [tuple(m[x] for x in p)]):
                yield p
        else:
            for x in adj[p[-1]]:
                if x not in p: yield from grow(p+(x,))
    for x in L:
        if x==min(m[x] for m in autos): yield from grow((x,))

def slit(p):
    fs=list(map(list,F))
    for i,(a,v,b) in enumerate(zip(p,p[1:],p[2:])):
        for j,t in wedges[a,v,b]: fs[j][t]=18+i
    fs=tuple(tuple(sorted(f)) for f in fs)
    es=Counter(e for f in fs for e in it.combinations(f,2))
    N=[set() for _ in range(23)]
    for a,b in es: N[a].add(b); N[b].add(a)
    r=nx.Graph()
    r.add_edges_from(e for e,k in es.items() if k==1)
    assert sorted(set(es.values()))==[1,2] and all(N) and 23-len(es)+len(fs)==1
    assert nx.is_connected(r) and len(r)==12 and all(k==2 for v,k in r.degree())
    return fs,N

def solver(fs,N,mark,protect):
    s=Solver(name='g4')
    def c(v,i): return 4*v+i+1
    for v in range(len(N)):
        s.add_clause([c(v,i) for i in range(4)])
        for a,b in it.combinations(range(4),2): s.add_clause([-c(v,a),-c(v,b)])
    inequalities={e for f in mark for e in it.combinations(f,2)}
    for v in protect:
        nb=sorted(N[v])
        if len(nb)==2: inequalities.add(tuple(nb))
        if len(nb)>=3:
            for a,b in it.combinations(range(4),2):
                s.add_clause([c(w,i) for w in nb for i in (a,b)])
    for a,b in inequalities:
        for i in range(4): s.add_clause([-c(a,i),-c(b,i)])
    if mark:
        for i,v in enumerate(mark[0]): s.add_clause([c(v,i)])
    else: s.add_clause([c(0,0)])
    return s

def colors(s,n):
    m=set(s.get_model())
    return [next(i for i in range(4) if 4*v+i+1 in m) for v in range(n)]

def mask(vs): return sum(1<<v for v in set(vs))

def census(fs,N):
    n=len(N)
    with solver(fs,N,fs,()) as s:
        defect=Counter()
        while s.solve():
            c=colors(s,n)
            D=mask(v for v in range(n) if len({c[w] for w in N[v]})<min(3,len(N[v])))
            defect[D]+=1
            s.add_clause([-(4*v+i+1) for v,i in enumerate(c)])
    assert defect and 0 not in defect
    size=1<<n
    T=np.arange(size,dtype=np.uint32)
    proper=np.zeros(size,dtype=np.bool_)
    proper[list(defect)]=True
    nf=np.zeros(size,dtype=np.uint8)
    for f in fs:
        m=mask(f)
        nf+=(T&m)==m
    del T
    ways=np.left_shift(np.int64(1),nf.astype(np.int64))
    for i in range(n):
        b=1<<i
        t=ways.reshape(-1,2*b)
        t[:,b:]-=t[:,:b]
        q=proper.reshape(-1,2*b)
        q[:,b:]|=q[:,:b]
    # ways[T] is the number of markings whose union is exactly T.
    # proper[T] iff at least one proper coloring has all its defects in T.
    assert ways.min()>=0 and int(ways.sum())==1<<len(fs)
    blocked=(ways>0)&~proper
    k=int(nf[blocked].max())
    hardest=np.flatnonzero(blocked&(nf==k))
    pc=np.zeros(size,dtype=np.uint8)
    for i in range(n):
        b=1<<i
        pc[b:2*b]=pc[:b]+1
    info=dict(proper_orbits=sum(defect.values()),defect_masks=len(defect),
              realizable_T=int(np.count_nonzero(ways)),proper_blocked_T=int(blocked.sum()),
              proper_blocked_markings=int(ways[blocked].sum()),
              min_untouched_to_block=n-int(pc[blocked].max()),
              most_marks_blocking_proper=k,number_with_most=len(hardest))
    return info,[int(t) for t in hardest]

def ie_count(N,marks):
    n=len(N)
    touched={v for f in marks for v in f}
    H=set(marks)
    P=set()
    for v in set(range(n))-touched:
        nb=tuple(sorted(N[v]))
        if len(nb)>=3: H.add(nb)
        if len(nb)==2: P.add(nb)
    def term(J):
        par=list(range(n))
        def root(v):
            while v!=par[v]: v=par[v]
            return v
        for a,b in J: par[root(a)]=root(b)
        roots=sorted({root(v) for v in range(n)})
        pos=[roots.index(root(v)) for v in range(n)]
        masks=sorted({mask(pos[v] for v in h) for h in H},key=int.bit_count)
        if any(m.bit_count()<3 for m in masks): return 0
        I=np.arange(1<<(len(roots)-1),dtype=np.uint32)
        z=np.ones(len(I),dtype=np.bool_)
        minimal=[]
        for m in masks:
            if any((m&s)==s for s in minimal): continue
            t=I&m
            z&=(t!=0)&(t!=m)
            minimal.append(m)
        w=z.astype(np.int32)
        b=1
        while b<len(w):
            q=w.reshape(-1,2*b)
            a,c=q[:,:b],q[:,b:]
            d=a-c
            a+=c
            c[:]=d
            b*=2
        vals,nums=np.unique(w,return_counts=True)
        total=sum(int(v)**3*int(j) for v,j in zip(vals,nums))
        out,rem=divmod(total,len(w))
        assert not rem and out>=0
        return out
    terms=[(J,term(J)) for k in range(len(P)+1) for J in it.combinations(sorted(P),k)]
    return sum((-1)**len(J)*x for J,x in terms),terms

hard=[]
total=0
for p in paths6():
    fs,N=slit(p)
    with solver(fs,N,fs,range(23)) as s:
        if not s.solve(): hard.append((p,fs,N))
    total+=1
print("6-edge slits",total,"without simultaneous proper witness",len(hard),flush=True)
assert total==1308 and len(hard)==4
for p,fs,N in hard:
    info,ts=census(fs,N)
    print("path",p,info,flush=True)
    records=[]
    for T in ts:
        marks=tuple(f for f in fs if mask(f)&T==mask(f))
        U=[v for v in range(23) if not T>>v&1]
        assert mask(v for f in marks for v in f)==T
        cnt,terms=ie_count(N,marks)
        assert cnt>0
        with solver(fs,N,marks,U) as s:
            assert s.solve()
            c=colors(s,23)
        nbs=[set(nb) for nb in N]
        for j,f in enumerate(marks,23):
            missing=set(range(4))-{c[v] for v in f}
            assert len(missing)==1
            c.append(missing.pop())
            nbs.append(set(f))
            for v in f: nbs[v].add(j)
        assert all(len({c[w] for w in nb})>=min(3,len(nb)) for nb in nbs)
        assert any(c[v]==c[w] for v in range(23) for w in N[v])
        records.append((cnt,U,terms,''.join(map(str,c[:23]))))
    print("max-mark proper obstructions: pinned extendable core counts",
          sorted(Counter(a[0] for a in records).items()),"minimum record",min(records),
          "elapsed",round(time.monotonic()-start,2),flush=True)
```
