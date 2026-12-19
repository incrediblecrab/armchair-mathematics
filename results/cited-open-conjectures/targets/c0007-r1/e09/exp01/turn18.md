```python
from itertools import combinations, combinations_with_replacement
from collections import Counter, defaultdict
from functools import lru_cache
from threading import Timer
from time import monotonic
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# Lift turn 17's residual projection to BOTH full 12-sets. In particular,
# a globally degree-six vertex i in one block is red to x and all of the
# other block. Its red neighbourhood A contains that block as its unique T.
start=monotonic()
V=tuple(range(12))
P=tuple(combinations(V,2))
idx={p:k for k,p in enumerate(P)}
def path(s):
    a,b,c,d,e,f=s
    return ((a,f),(b,f),(b,e),(c,e),(c,d))
cs=[[1+idx[p] for p in combinations(s,2)] for s in combinations(V,3)]
cs += [[-1-idx[p] for p in path(s)] for s in combinations(V,6)]
cat=[]
with Solver(name="g4",bootstrap_with=cs) as sol:
    while sol.solve():
        m=set(sol.get_model())
        T=sum(1<<k for k in range(66) if k+1 in m)
        cat.append(T)
        sol.add_clause([-(k+1) if T>>k&1 else k+1 for k in range(66)])
assert Counter(t.bit_count() for t in cat)=={37:30,38:271}

full=(1<<4096)-1
sup=[full]*4096
for v in V:sup[1<<v]=sum(1<<m for m in range(4096) if m>>v&1)
for m in range(1,4096):
    b=m&-m
    if m!=b:sup[m]=sup[b]&sup[m^b]
weight=[sum(1<<m for m in range(4096) if m.bit_count()==k) for k in range(13)]
def bits(b):
    while b:
        v=b&-b;b^=v
        yield v.bit_length()-1
patterns=[]
for gap in range(13):
    order=list(V);order.insert(gap,12)
    shapes=set()
    for K in combinations(V,5):
        S=tuple(v for v in order if v==12 or v in K)
        fixed=touch=0
        for p in path(S):
            if 12 in p:touch|=1<<min(p)
            else:fixed|=1<<idx[tuple(sorted(p))]
        shapes.add((fixed,touch))
    patterns.append(shapes)

# These are exactly the size splits that had ANY surviving residual
# crossing matrix in turn 17; that run had no UNKNOWN or unattempted case.
splits=((90,37,37,3,5),(90,37,37,4,5),(90,37,37,5,5),
        (90,37,38,5,4),(89,37,37,4,5),(89,37,37,5,5))
reps=[]; ext=[]
for T in sorted(cat):
    z=T.bit_count()
    R=nx.Graph();R.add_nodes_from(V);R.add_edges_from(p for i,p in enumerate(P) if not T>>i&1)
    for k,H in enumerate(reps):
        gm=nx.isomorphism.GraphMatcher(R,H)
        if gm.is_isomorphic():
            perm=gm.mapping
            break
    else:
        k=len(reps);reps.append(R);ext.append(set());perm={i:i for i in V}
    allowed=0
    for shapes in patterns:
        good=sum(weight[3:43-z])
        for fixed,touch in shapes:
            if T&fixed==fixed:good&=~sup[touch]
        allowed|=good
    for m in bits(allowed):
        ext[k].add(sum(1<<perm[v] for v in bits(m)))
margins=defaultdict(list)
for k,(R,M) in enumerate(zip(reps,ext)):
    aut=list(nx.isomorphism.GraphMatcher(R,R).isomorphisms_iter())
    seen=set()
    for m in sorted(M):
        if m in seen:continue
        seen.update(sum(1<<f[i] for i in bits(m)) for f in aut)
        margins[66-R.number_of_edges(),m.bit_count()].append((k,m))
print("rooted (T, x-neighbour mask) orbit counts",
      {k:len(v) for k,v in sorted(margins.items())},flush=True)

@lru_cache(None)
def meta(root):
    k,m=root
    R=reps[k]; I=tuple(i for i in V if not m>>i&1)
    edges=tuple((i,j) for i,j in P if i in I and j in I and R.has_edge(i,j))
    tau=len(I)-max(map(len,nx.find_cliques(nx.complement(R.subgraph(I)))))
    return I,edges,tau

@lru_cache(None)
def compositions(c):
    # All labelled row-sum vectors on twelve vertices with exactly c
    # crossing edges. Independent of graph types and their orders.
    bars=np.asarray(list(combinations(range(c+11),11)),dtype=np.int8)
    return np.diff(np.column_stack((np.full(len(bars),-1,dtype=np.int8),bars,
                                    np.full(len(bars),c+11,dtype=np.int8))),axis=1)-1

@lru_cache(None)
def domain(root,b,w,e,tau):
    k,m=root; R=reps[k]
    z=66-R.number_of_edges();d=m.bit_count()
    c=b-z-w-d-e
    I,E,_=meta(root)
    A=compositions(c)
    A=A[A.max(axis=1)<=42-w]
    # Each red pair ij in I must cover the opposite residual red graph.
    for i,j in E:
        A=A[A[:,i]+A[:,j]>=tau]
        if not len(A):return ()
    # For ii of internal blue degree six that is red to x, row sum zero
    # is equivalent to global degree six. Check its exact e(A), the
    # T-uniqueness constraints on C, and the degree-six neighbour theorem.
    potential=[i for i in I if R.degree(i)==5]
    for i in potential:
        K=list(R[i]);redx=[j for j in K if not m>>j&1]
        r=len(redx)
        val=w+15-r+e+A[:,K].sum(axis=1)
        good=(val>=58)&(val<=b-29)
        if not 1<=r<e:good[:]=False
        for j in redx:
            # In C={x}+K the only red edges are the r edges from x.
            # A degree-five vertex in A must have exactly T as its red
            # neighbourhood. The pair x,j also must cover each red T edge.
            good &= A[:,j]>=max(2,7-e)
        mates=[j for j in potential if j!=i and not R.has_edge(i,j)]
        if mates:good &= (A[:,mates]==0).any(axis=1)
        else:good[:]=False
        A=A[(A[:,i]!=0)|good]
        if not len(A):return ()
    # Induced peeling for the opposite T plus x and any one or two of
    # the current block. Use the tightest bound with and without x.
    for i,j in P:
        lim=46-w-int(not R.has_edge(i,j))
        lim=min(lim,50-w-e-int(not R.has_edge(i,j))-((m>>i)&1)-((m>>j)&1))
        A=A[A[:,i]+A[:,j]<=lim]
        if not len(A):return ()
    return tuple(map(bytes,A))

def support_code(row):
    return sum(1<<i for i,w in enumerate(row) if w)
@lru_cache(None)
def groups(root,b,w,e,tau):
    ds=defaultdict(list)
    for row in domain(root,b,w,e,tau):ds[support_code(row)].append(row)
    out=[]
    for supp,rows in ds.items():
        # If i has a red residual neighbour with zero crossing degree,
        # the crossing neighbours of i alone cover the opposite residual.
        force=0
        for i,j in meta(root)[1]:
            if not supp>>i&1:force|=1<<j
            if not supp>>j&1:force|=1<<i
        out.append((supp,force,tuple(rows)))
    return tuple(out)

def compatible(g,h,c):
    out=[]
    for s,f,rows in g:
        for t,u,cols in h:
            df=f.bit_count();du=u.bit_count()
            # Every cell of f times u is mandatory, by its red rectangle
            # with a zero row and a zero column.
            if df*du>c:continue
            rr=[r for r in rows if max(r)<=t.bit_count() and
                all(r[i]>=du for i in bits(f))]
            if not rr:continue
            cc=[v for v in cols if max(v)<=s.bit_count() and
                all(v[j]>=df for j in bits(u))]
            if cc:out.append((s,t,f,u,rr,cc))
    return out

# On the remaining support cases the crossing matrix is tiny. Enumerate
# it with exact column ranges and ALL red-rectangle clauses, certifying
# every negative SAT answer by independent reverse unit propagation.
def rup(cs,proof):
    with Solver(name='m22',bootstrap_with=cs) as ck:
        if not ck.propagate()[0]:return 0
        n=0
        for line in proof:
            if line.startswith('d'):continue
            c=list(map(int,line.split()))
            assert c.pop()==0
            assert not ck.propagate(assumptions=[-u for u in c])[0],("not RUP",n)
            n+=1
            if not c:return n
            ck.add_clause(c)
        assert not ck.propagate()[0]
        return n

def matrix(g,h,case):
    s,t,f,u,rows,cols=case
    S=list(bits(s));T=list(bits(t))
    pool=IDPool()
    X={(i,j):pool.id() for i in S for j in T}
    cs=[[X[i,j]] for i in bits(f) for j in bits(u)]
    for i,j in meta(g)[1]:
        for a,b in meta(h)[1]:
            cs.append([X[p] for p in ((i,a),(i,b),(j,a),(j,b)) if p in X])
    def select(dom,indices,lines):
        # Compress all degree vectors to an exact prefix trie; one
        # selected child at each level enforces its corresponding degree.
        guards={}
        for i,line in zip(indices,lines):
            for d in {r[i] for r in dom}:
                v=pool.id();guards[i,d]=v
                enc=CardEnc.equals(line,bound=d,vpool=pool,encoding=EncType.seqcounter)
                cs.extend([-v]+cl for cl in enc.clauses)
        nodes={():None}; kids=defaultdict(set)
        for r in dom:
            pre=()
            for i in indices:
                nex=pre+(r[i],)
                if nex not in nodes:
                    v=pool.id();nodes[nex]=v
                    kids[pre].add(v);cs.append([-v,guards[i,r[i]]])
                pre=nex
        for pre,children in kids.items():
            cs.append(([-nodes[pre]] if pre else [])+sorted(children))
    select(rows,S,[[X[i,j] for j in T] for i in S])
    select(cols,T,[[X[i,j] for i in S] for j in T])
    with Solver(name="g4",bootstrap_with=cs,with_proof=True) as sol:
        sol.conf_budget(6000)
        ans=sol.solve_limited()
        if ans is None:return "UNKNOWN",0
        if not ans:return "RUP",rup(cs,sol.get_proof())
        m=set(sol.get_model())
        return "matrix-only",tuple(p for p,v in X.items() if v in m)

for b,z,w,d,e in splits:
    counts=Counter(); first=None; proofs=0
    left=margins[z,d];right=margins[w,e]
    pairs=(combinations_with_replacement(left,2) if (z,d)==(w,e)
           else ((g,h) for g in left for h in right))
    for g,h in pairs:
        if monotonic()-start>232:counts["unattempted root pairs"]+=1;continue
        G=groups(g,b,w,e,meta(h)[2]);H=groups(h,b,z,d,meta(g)[2])
        if not G or not H:counts["empty degree domain"]+=1;continue
        cases=compatible(G,H,b-z-w-d-e)
        if not cases:counts["forced rectangle arithmetic"]+=1;continue
        counts["support cases"]+=len(cases)
        for n,case in enumerate(cases):
            if monotonic()-start>232:
                counts["incomplete root pairs"]+=1;break
            ans,val=matrix(g,h,case)
            if ans=="RUP":counts["RUP support cases"]+=1;proofs+=val;continue
            counts[ans+" root pairs"]+=1
            if ans=="matrix-only" and first is None:
                # Decode in one explicit order, but do not assume that
                # this order (or any other order) avoids the blue AP6.
                blue=set()
                for off,root in ((0,g),(12,h)):
                    k,m=root
                    blue.update((i+off,j+off) for i,j in P if not reps[k].has_edge(i,j))
                    blue.update((i+off,24) for i in bits(m))
                blue.update((i,12+j) for i,j in val)
                assert len(blue)==b
                assert not any(all(p not in blue for p in combinations(K,2))
                               for K in combinations(range(25),5))
                first=hex(sum(1<<k for k,p in enumerate(combinations(range(25),2)) if p in blue))
            break
        else:counts["all supports RUP"]+=1
    print("split",b,z,w,d,e,dict(counts),"RUP additions",proofs,
          "first unordered blue mask",first,"elapsed",round(monotonic()-start,1),flush=True)
```
