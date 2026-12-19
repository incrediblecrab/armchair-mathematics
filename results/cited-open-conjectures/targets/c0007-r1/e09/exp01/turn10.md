```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.solvers import Solver

# Cover an entire pointer-budget slice: q=e(B)+e(A,B)=25 and all six B
# precede the first degree-six vertex x. Unlike x=25, this permits C and T
# vertices AFTER x. The two budgets give (89,58) and (90,59).
start = monotonic()
B = tuple(range(6))
pairs = tuple(combinations(B,2))
atlas = [g for g in nx.graph_atlas_g() if len(g)==6]

@lru_cache(None)
def parts(k,n):
    if n<0: return ()
    if k==0: return ((),) if n==0 else ()
    return tuple((i,)+u for i in range(n+1) for u in parts(k-1,n-i))

def ap(S):
    a,b,c,d,e,f=S
    return ((a,f),(b,f),(b,e),(c,e),(c,d))

def first_order(G):
    # G is red on B; x=6 is blue to all B and is after B.
    for p in permutations(B):
        if all(any(G.has_edge(i,j) for i,j in ap(S) if 6 not in (i,j))
               for S in combinations(p+(6,),6)):
            return p
    return None

def bprofiles():
    out=[]
    for G in atlas:
        r=G.number_of_edges()
        # At most 18 blue edges on B+x. All B have degree >=7.
        if not 3<=r<=4: continue
        if max(map(len,nx.find_cliques(G)))>=5: continue
        if max(map(len,nx.find_cliques(nx.complement(G))))>=5: continue
        if first_order(G) is None: continue
        autos=list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
        seen=set()
        for z in parts(6,4-r):
            t=tuple(G.degree(i)+1+z[i] for i in B)
            if t in seen: continue
            seen.update(tuple(t[f[i]] for i in B) for f in autos)
            ok=True
            for k,cap in ((2,12),(3,5),(4,0)):
                for S in combinations(B,k):
                    if not all(G.has_edge(*p) for p in combinations(S,2)):continue
                    common=sum(all(G.has_edge(i,j) for i in S) for j in B if j not in S)
                    if sum(t[i] for i in S)<18+common-cap:ok=False
            if ok:out.append((G,t))
    return out

bs=bprofiles()
print("all q=25, s=6 unordered B profiles:",[(sorted(g.edges()),t) for g,t in bs],flush=True)
assert len(bs)==1
G,t=bs[0]
active=[i for i in B if G.degree(i)]
assert len(active)==4 and all(G.degree(i)==2 and t[i]==3 for i in active)
assert all(t[i]==1 for i in B if i not in active)
side=nx.bipartite.color(G.subgraph(active))
assert sorted(Counter(side.values()).values())==[2,2]

# Every red edge of this C4 is tight: its endpoints' blue A-neighbourhoods
# partition the same C=A\T, by uniqueness of the red-triangle-free 12-set.
# Thus every C vertex sees exactly TWO active B vertices, and the two
# colour classes of C4 attach to complementary triples in C.
def cprofiles(a,z):
    out=[]
    for H in atlas:  # H is RED on C
        r=H.number_of_edges()
        if r==0 or max(map(len,nx.find_cliques(H)))>=4: continue
        low=[H.degree(i)+1 if H.degree(i) else 0 for i in B]
        for extra in parts(6,a-z-15+r-sum(low)):
            h=tuple(d+e for d,e in zip(low,extra))
            if max(h)>42-z:continue
            if any(h[i]+h[j]<7 for i,j in H.edges()):continue
            if any(sum(h[i] for i in S)<12 for S in combinations(B,3)
                   if all(H.has_edge(*p) for p in combinations(S,2))):continue
            # e(Y) >= e(C)+e(B)+6+12 for Y=C+B+x.
            if (15-r)+(15-G.number_of_edges())+6+12>42:continue
            out.append((H,h))
    return out

roots=[]
for budget,a in ((90,59),(89,58)):
    for z in (37,38):
        good=cprofiles(a,z)
        print("budget,e(A),e(T), profiles surviving e(Y)<=42:",budget,a,z,
              [(sorted(H.edges()),h) for H,h in good],flush=True)
        for H,h in good:
            for U in combinations(B,3):
                # If saturated already, the two inactive B vertices can
                # only attach to T, not C. Check that premise explicitly.
                assert 15-H.number_of_edges()+11+6+12==42
                Y=nx.Graph()
                Y.add_nodes_from(range(13))
                Y.add_edges_from(p for p in pairs if not G.has_edge(*p))
                Y.add_edges_from((i,12) for i in B)
                Y.add_edges_from((6+i,6+j) for i,j in pairs if not H.has_edge(i,j))
                Y.add_edges_from((i,6+j) for i in active for j in B if (j in U)==bool(side[i]))
                assert Y.number_of_edges()==42
                for v in Y: Y.nodes[v]["part"]=0 if v<6 else 1 if v<12 else 2
                if any(nx.is_isomorphic(Y,Z,node_match=lambda d,e:d["part"]==e["part"])
                       for Z in roots):continue
                roots.append(Y)
print("distinct rooted ordered-realizability tests:",len(roots),flush=True)

def rup(cs,proof):
    with Solver(name="m22",bootstrap_with=cs) as ck:
        if not ck.propagate()[0]:return 0
        count=0
        for line in proof:
            if line.startswith("d"):continue
            c=list(map(int,line.split()))
            assert c.pop()==0
            assert not ck.propagate(assumptions=[-u for u in c])[0],("not RUP",count)
            count+=1
            if not c:return count
            ck.add_clause(c)
        assert not ck.propagate()[0],"no checked contradiction"
        return count

def order_test(Y,xlast,sec):
    W=tuple(Y)
    lt0={p:k+1 for k,p in enumerate(combinations(W,2))}
    def lt(i,j):
        return lt0[i,j] if i<j else -lt0[j,i]
    cs=[]
    for i,j,k in combinations(W,3):
        cs.extend([[-lt(i,j),-lt(j,k),lt(i,k)],[lt(i,j),lt(j,k),-lt(i,k)]])
    for i in (range(12) if xlast else B):cs.append([lt(i,12)])
    # Free swaps of true/false twins in the SAME rooted part preserve
    # every condition of this projected test.
    for i,j in combinations(W,2):
        if Y.nodes[i]["part"]==Y.nodes[j]["part"] and (set(Y[i])-{j})==(set(Y[j])-{i}):
            cs.append([lt(i,j)])
    # Each directed simple blue path a,f,b,e,c,d forbids exactly the
    # linear-order condition a<b<c<d<e<f. Enumerate paths, NOT induced paths.
    adj=[set(Y[v]) for v in W]
    for a in W:
        for f in adj[a]:
            for b in adj[f]-{a}:
                for e in adj[b]-{a,f}:
                    for c in adj[e]-{a,b,f}:
                        for d in adj[c]-{a,b,e,f}:
                            cs.append([-lt(a,b),-lt(b,c),-lt(c,d),-lt(d,e),-lt(e,f)])
    with Solver(name="g4",bootstrap_with=cs,with_proof=True) as sol:
        timer=Timer(sec,sol.interrupt);timer.start()
        try: answer=sol.solve_limited(expect_interrupt=True)
        finally: timer.cancel();timer.join()
        if answer is None:return "UNKNOWN",sol.accum_stats()["conflicts"]
        if not answer:return "RUP",rup(cs,sol.get_proof())
        m=set(sol.get_model())
        order=tuple(sorted(W,key=lambda j:sum(lt(i,j) in m for i in W if i!=j)))
        assert all(order.index(i)<order.index(12) for i in B)
        assert not xlast or order[-1]==12
        bad=sum(all(Y.has_edge(*p) for p in ap(S)) for S in combinations(order,6))
        assert not bad
        return "ordered-Y-only",order

counts=Counter()
for i,Y in enumerate(roots):
    mask=hex(sum(1<<k for k,p in enumerate(combinations(range(13),2)) if Y.has_edge(*p)))
    out=order_test(Y,False,12)
    print("Y",i,"blue mask",mask,"B before x:",out,flush=True)
    counts["B before x",out[0]]+=1
    if out[0]!="RUP":
        out=order_test(Y,True,12)
        print("  additionally x last:",out,flush=True)
    counts["x last",out[0]]+=1
print("results",dict(counts),"elapsed",round(monotonic()-start,1),flush=True)
```
