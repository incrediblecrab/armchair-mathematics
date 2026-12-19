```python
from itertools import combinations, combinations_with_replacement
from collections import Counter, defaultdict
from functools import lru_cache
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.solvers import Solver

# A disjoint-T avoider can be reduced by deleting ONLY crossing blue edges
# until its crossing set is inclusion-minimal. This preserves both T's.
# Every remaining crossing edge must belong to a red-K5 obstruction with x:
# the crossing set is EXACTLY a minimal transversal of the red rectangles
# on the two red neighbourhoods of x. The reduced graph still needs >=89
# edges. Enumerate those transversals, rather than arbitrary cut matrices.
start=monotonic()
V=tuple(range(12)); P=tuple(combinations(V,2))
W=tuple(range(25)); Q=tuple(combinations(W,2))
ix={p:i for i,p in enumerate(P)}
iq={p:i for i,p in enumerate(Q)}
ALL=(1<<25)-1
def bits(b):
    while b:
        h=b&-b; b^=h
        yield h.bit_length()-1
def path(s):
    a,b,c,d,e,f=s
    return ((a,f),(b,f),(b,e),(c,e),(c,d))
def adj(mask):
    a=[0]*25
    for k in bits(mask):
        i,j=Q[k]
        a[i]|=1<<j;a[j]|=1<<i
    return a
def clique(a,s,k):
    if k==1:return bool(s)
    while s.bit_count()>=k:
        h=s&-s;s^=h
        if clique(a,s&a[h.bit_length()-1],k-1):return True
    return False

def easy(mask):
    a=adj(mask)
    deg=[s.bit_count() for s in a]
    b=mask.bit_count()
    if clique(a,ALL,6):return "blue K6"
    red=[ALL^a[i]^(1<<i) for i in W]
    low=sum(1<<i for i in W if deg[i]==6)
    if min(deg)!=6:return "minimum degree"
    for i in bits(low):
        if not (a[i]&low):return "isolated degree-six vertex"
        A=red[i]
        e=sum((A&a[j]).bit_count() for j in bits(A))//2
        if not 58<=e<=b-29:return "anchor budget"
    # Peeling directly on either T augmented by up to four outsiders.
    for T in ((1<<12)-1,((1<<12)-1)<<12):
        z=sum((a[i]&T).bit_count() for i in bits(T))//2
        O=tuple(bits(ALL^T))
        weights={i:(a[i]&T).bit_count() for i in O}
        for k in (1,2,3,4):
            for S in combinations(O,k):
                if z+sum(weights[i] for i in S)+sum((a[i]>>j)&1 for i,j in combinations(S,2))>38+4*k:
                    return "induced T budget"
    # A blue edge can be deleted without creating a red K5 exactly
    # when its endpoints' common red neighbours have no red triangle.
    redundant=[(i,j) for i,j in Q if a[i]>>j&1 and not clique(red,red[i]&red[j],3)]
    if b==89 and redundant:return "deletion to 88"
    if b==90:
        for m,(i,j) in enumerate(redundant):
            red[i]|=1<<j;red[j]|=1<<i
            can=any(not clique(red,red[u]&red[v],3) for u,v in redundant[m+1:])
            red[i]^=1<<j;red[j]^=1<<i
            if can:return "deletion to 88"
    for i,j in Q:
        if not red[i]>>j&1:continue
        common=red[i]&red[j]
        if common.bit_count()>12:return "red pair cap"
        for k in bits(common&~((1<<(j+1))-1)):
            if (common&red[k]).bit_count()>5:return "red triple cap"
    return None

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

def order_test(mask,seconds=2):
    a=adj(mask)
    def lt(i,j):
        return 1+iq[i,j] if i<j else -1-iq[j,i]
    cs=[]
    for i,j,k in combinations(W,3):
        cs.extend([[-lt(i,j),-lt(j,k),lt(i,k)],[lt(i,j),lt(j,k),-lt(i,k)]])
    for i,j in Q:
        if a[i]&~(1<<j)==a[j]&~(1<<i):cs.append([lt(i,j)])
    nb=[set(bits(s)) for s in a]
    for v in W:
        for f in nb[v]:
            for b in nb[f]-{v}:
                for e in nb[b]-{v,f}:
                    for c in nb[e]-{v,b,f}:
                        for d in nb[c]-{v,b,e,f}:
                            cs.append([-lt(v,b),-lt(b,c),-lt(c,d),-lt(d,e),-lt(e,f)])
    with Solver(name="g4",bootstrap_with=cs,with_proof=True) as sol:
        timer=Timer(seconds,sol.interrupt);timer.start()
        try: answer=sol.solve_limited(expect_interrupt=True)
        finally:timer.cancel();timer.join()
        if answer is None:return "order UNKNOWN",0
        if not answer:return "order RUP",rup(cs,sol.get_proof())
        model=set(sol.get_model())
        order=tuple(sorted(W,key=lambda j:sum(lt(i,j) in model for i in W if i!=j)))
        M=sum(1<<iq[i,j] for i,j in Q if a[order[i]]>>order[j]&1)
        blue={p for i,p in enumerate(Q) if M>>i&1}
        rk=sum(all(p not in blue for p in combinations(S,2)) for S in combinations(W,5))
        ap=sum(all(p in blue for p in path(S)) for S in combinations(W,6))
        assert rk==ap==0 and len(blue)==mask.bit_count()
        print("FULL VERIFIED ORDERED BLUE MASK",hex(M),"budget",len(blue),
              "red K5",rk,"of 53130; blue AP6",ap,"of 177100",flush=True)
        raise SystemExit

samples=[
"2d7d4ac592645f4ce2fc00040880030005204710212000b0001648109900017c001338000bf",
"2d7d4ac592645f4ce2fd00040880030005204710212000b0001660009900017c001338000bf",
"2d7d4ac592645f4ce2fc00040880030005800710212000b2001648109900017c001338000bf",
"2d5638f60e0d1f1ff83c000c1080030005800740012000b0001658209900017c001338000bf",
"2d7d4ac592645f4ce2fc00040880030005204710212000b0001660009900017c001338000bf",
"2d7d4ac592645f4ce2fd00040880030005800740012000b0001648109900017c001338000bf"]
for i,s in enumerate(samples):
    M=int(s,16)
    a=adj(M)
    assert not clique([ALL^a[i]^(1<<i) for i in W],ALL,5)
    print("turn-18 mask",i+1,"budget",M.bit_count(),"structural exclusion",easy(M),
          "independent order test",order_test(M),flush=True)

# Generate every rooted margin up to isomorphism from all 301 ordered T's.
cs=[[1+ix[p] for p in combinations(S,2)] for S in combinations(V,3)]
cs += [[-1-ix[p] for p in path(S)] for S in combinations(V,6)]
cat=[]
with Solver(name="g4",bootstrap_with=cs) as sol:
    while sol.solve():
        m=set(sol.get_model())
        T=sum(1<<i for i in range(66) if i+1 in m)
        cat.append(T)
        sol.add_clause([-(i+1) if T>>i&1 else i+1 for i in range(66)])
assert Counter(t.bit_count() for t in cat)=={37:30,38:271}
full=(1<<4096)-1
sup=[full]*4096
for v in V:sup[1<<v]=sum(1<<m for m in range(4096) if m>>v&1)
for m in range(1,4096):
    h=m&-m
    if h!=m:sup[m]=sup[h]&sup[m^h]
weights=[sum(1<<m for m in range(4096) if m.bit_count()==k) for k in range(13)]
shapes=[]
for gap in range(13):
    order=list(V);order.insert(gap,12)
    shapes0=set()
    for K in combinations(V,5):
        S=tuple(i for i in order if i==12 or i in K)
        fixed=touch=0
        for i,j in path(S):
            if 12 in (i,j):touch|=1<<min(i,j)
            else:fixed|=1<<ix[min(i,j),max(i,j)]
        shapes0.add((fixed,touch))
    shapes.append(shapes0)
reps=[]; ext=[]
for T in sorted(cat):
    R=nx.Graph();R.add_nodes_from(V);R.add_edges_from(p for i,p in enumerate(P) if not T>>i&1)
    for k,H in enumerate(reps):
        gm=nx.isomorphism.GraphMatcher(R,H)
        if gm.is_isomorphic():
            perm=gm.mapping;break
    else:
        k=len(reps);reps.append(R);ext.append(set());perm={i:i for i in V}
    allowed=0
    for sh in shapes:
        good=sum(weights[3:43-T.bit_count()])
        for fixed,touch in sh:
            if T&fixed==fixed:good&=~sup[touch]
        allowed|=good
    for m in bits(allowed):
        ext[k].add(sum(1<<perm[i] for i in bits(m)))
margins=defaultdict(list)
for k,(R,M) in enumerate(zip(reps,ext)):
    aut=list(nx.isomorphism.GraphMatcher(R,R).isomorphisms_iter())
    seen=set()
    for m in sorted(M):
        if m in seen:continue
        seen.update(sum(1<<f[i] for i in bits(m)) for f in aut)
        margins[66-R.number_of_edges(),m.bit_count()].append((k,m))

@lru_cache(None)
def meta(root):
    k,m=root
    J=reps[k].subgraph([i for i in V if not m>>i&1])
    edges=tuple(sorted(tuple(sorted(p)) for p in J.edges()))
    tau=len(J)-max(map(len,nx.find_cliques(nx.complement(J))))
    D=nx.Graph();D.add_nodes_from(range(24))
    D.add_edges_from((i,12+j) for i in J for j in J[i])
    mu2=len(nx.algorithms.bipartite.maximum_matching(D,top_nodes=V))//2
    return edges,tau,mu2
@lru_cache(None)
def side(root,off):
    k,m=root
    return (sum(1<<iq[i+off,j+off] for i,j in P if not reps[k].has_edge(i,j)) |
            sum(1<<iq[i+off,24] for i in bits(m)))
cells=[1<<iq[i,12+j] for i in V for j in V]

def covers(g,h,c):
    G,tg,mg=meta(g); H,th,mh=meta(h)
    if max(mg*th,mh*tg)>2*c:return
    rects=[sum(1<<(12*i+j) for i in p for j in q) for p in G for q in H]
    rows=list(zip(*[tuple(bits(r)) for r in rects])) if rects else ()
    through=[0]*144
    for k,r in enumerate(rects):
        for v in bits(r):through[v]|=1<<k
    # Branch on the first selected cell of an uncovered rectangle.
    # Banning earlier alternatives on later branches gives a disjoint tree.
    def dfs(unhit,chosen,ban,left):
        if not unhit:
            if not left and all(any((r&chosen)==(1<<v) for r in rects) for v in bits(chosen)):
                yield chosen
            return
        if left==0:return
        pack=0; used=0; best=None; bestk=5
        for j in bits(unhit):
            r=rects[j]&~ban
            if not r:return
            if not r&used:
                used|=r;pack+=1
                if pack>left:return
            w=r.bit_count()
            if w<bestk:best=r;bestk=w
        for v in bits(best):
            b=1<<v
            yield from dfs(unhit&~through[v],chosen|b,ban,left-1)
            ban|=b
    yield from dfs((1<<len(rects))-1,0,0,c)

# First finish the arithmetic enumeration. Keep a bounded, reproducible
# queue for exact order tests; never call an untested matrix an exclusion.
splits=((89,37,37,5,5),(89,37,37,4,5),
        (90,37,37,5,5),(90,37,37,4,5),(90,37,37,3,5),(90,37,38,5,4))
queue=[]; results={}; statuses={}
for split in splits:
    b,z,w,d,e=split
    left=margins[z,d];right=margins[w,e]
    pairs=list(combinations_with_replacement(left,2)) if (z,d)==(w,e) else [(g,h) for g in left for h in right]
    counts=Counter(); unresolved=0
    for gi,(g,h) in enumerate(pairs):
        if monotonic()-start>155:break
        survivor=False
        for C in covers(g,h,b-z-w-d-e):
            M=side(g,0)|side(h,12)|sum(cells[k] for k in bits(C))
            assert M.bit_count()==b
            status=easy(M)
            counts[status or "requires order"]+=1
            if status is None:
                survivor=True
                if len(queue)<5000:queue.append((split,gi,M))
        counts["root pairs finished"]+=1
        unresolved+=int(survivor)
    results[split]=counts
    statuses[split]=unresolved
    print("minimal-cut split",split,"total roots",len(pairs),"roots needing order",unresolved,
          "counts",dict(counts),"elapsed",round(monotonic()-start,1),flush=True)

# Finish as many of the remaining full-graph order branches as possible.
oc=Counter();steps=Counter();first={}
for split,gi,M in queue:
    if monotonic()-start>236:break
    ans,val=order_test(M,1.8)
    oc[split,ans]+=1
    if ans=="order RUP":steps[split]+=val
    else:first.setdefault(split,(gi,hex(M)))
print("ordered transversal tests",sorted(oc.items()),"RUP additions",dict(steps),
      "first unresolved per split",first,"elapsed",round(monotonic()-start,1),flush=True)
```
