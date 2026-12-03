```python
from itertools import combinations as C
from collections import Counter
from functools import lru_cache
from math import comb
from time import monotonic
from threading import Timer
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

start = monotonic()
upper = (0,5,12,18)  # maximum avoiding orders with red clique number <=0,1,2,3
atlas = nx.graph_atlas_g()

def cap(n):
    return comb(n,2) if n < 5 else 4*n-10

def audit(n,m):
    red = {p for t,p in enumerate(C(range(n),2)) if m>>t&1}
    K = sum(all(p in red for p in C(A,2)) for A in C(range(n),5))
    P = sum(all(p not in red for p in ((a,f),(b,f),(b,e),(c,e),(c,d)))
            for a,b,c,d,e,f in C(range(n),6))
    print("DIRECT",n,hex(m),"red K5",K,"/",comb(n,5),"blue AP6",P,"/",comb(n,6),flush=True)
    return K,P

m12 = int("55295ebbc1a0570",16)
red12 = {p for t,p in enumerate(C(range(12),2)) if m12>>t&1}
m24 = sum(1<<t for t,(i,j) in enumerate(C(range(24),2))
          if i//12!=j//12 or (i%12,j%12) in red12)
assert audit(24,m24)==(0,0)

# Check the numerical consequence of the hereditary relaxation independently.
# To disprove e<=86 at 25 it suffices to anchor minimum degree 6;
# its 18 red neighbors H have >=58 blue edges (turn 15).
# Enumerate all graphs on the six blue neighbors U and all cross degrees q.
def skeletons(budget,d):
    h = 24-d
    loH = {17:47,18:58}[h]
    for num,u in enumerate(g for g in atlas if len(g)==d):
        eu = u.number_of_edges()
        if eu+d>cap(d+1): continue
        low = [max(0,d-1-u.degree(j)) for j in range(d)]
        qcap = min(budget-loH-eu-d,2*(budget-eu-d)-h*d)
        if sum(low)>qcap: continue
        constraints = []
        for t in range(1,d+1):
            for T in C(range(d),t):
                s = set(T)
                e = sum(u.has_edge(i,j) for i,j in C(T,2))
                left = set(range(d))-s
                lb,ub = 0,t*h
                if not e:
                    cR = sum(all(not u.has_edge(i,j) for i in T) for j in left)
                    lb = h+cR-upper[4-t] if t<=4 else ub+1
                if e==comb(t,2):
                    # v and T form a blue clique, so t>=5 is impossible.
                    if t>=5: ub=-1
                    else:
                        cB=sum(all(u.has_edge(i,j) for i in T) for j in left)
                        ub=min(ub,(t-1)*h+(25,24,21,14,4)[t]-1-cB)
                ub=min(ub,cap(h+t)-loH-e)
                if t<=3:
                    incident = sum(u.degree(i) for i in T)-e
                    ub=min(ub,budget-{1:74,2:66,3:57}[t]-incident-t)
                constraints.append((T,lb,ub))
        @lru_cache(None)
        def feasible(q):
            branch=None
            merit=None
            for T,l,r in constraints:
                z=sum(q[j] for j in T)
                if z>r or sum(q)+max(0,l-z)>qcap: return False
                if z<l and (merit is None or (l-z,-len(T))>merit):
                    merit=(l-z,-len(T))
                    branch=T
            if branch is None: return True
            return any(feasible(q[:j]+(q[j]+1,)+q[j+1:]) for j in branch if q[j]<h)
        ok=feasible(tuple(low))
        feasible.cache_clear()
        if ok: yield num,u

cases86=list(skeletons(86,6))
cases87=list(skeletons(87,6))
print("root types at blue budgets <=86 and <=87:",
      [i for i,_ in cases86],[i for i,_ in cases87],flush=True)

# The 25-vertex lower edge bound is potentially decisive at 26, even
# though it is insufficient at 25. Each edge occurs in 24 vertex deletions.
print("26 deletion incidence: minimum sum",26*87,"maximum",24*cap(26),
      "hence any avoiding 26-graph would need at least",(26*87+23)//24,
      "blue edges, versus cap",cap(26),flush=True)

def timed(s,secs):
    timer=Timer(max(.02,secs),s.interrupt)
    timer.start()
    try: return s.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()

def replay(CNF,proof,deadline):
    with Solver(name="m22",bootstrap_with=CNF) as ch:
        for i,line in enumerate(proof):
            if i%500==0 and monotonic()>deadline: return False
            if line.startswith("d"): continue
            c=list(map(int,line.split()))
            if not c or c.pop()!=0: return False
            ok,_=ch.propagate(assumptions=[-x for x in c])
            if ok: return False
            if not c: return True
            ch.add_clause(c)
    return False

# Glue the entire unordered graph H onto v+U. The d distinguished vertices
# are U, d is the anchor v, and the final h vertices are H. Sort H by its
# incidence row to U, which loses no unordered possibility.
def glue(u,budget):
    n=25
    d=len(u)
    V=range(n)
    H=list(range(d+1,n))
    pairs=list(C(V,2))
    E={p:i for i,p in enumerate(pairs,1)}
    fixed={(i,j):u.has_edge(i,j) for i,j in C(range(d),2)}
    fixed.update({(i,d):True for i in range(d)})
    fixed.update({(d,i):False for i in H})
    CNF=[]
    top=len(E)
    def card(xs,k,lower):
        nonlocal top
        if (lower and k<=0) or (not lower and k>=len(xs)): return
        if (lower and k>len(xs)) or (not lower and k<0):
            CNF.append([])
            return
        card=(CardEnc.atleast if lower else CardEnc.atmost)(
            xs,bound=k,top_id=top,encoding=EncType.seqcounter)
        top=max(card.nv,top)
        CNF.extend(card.clauses)
    def edgecard(es,k,lower):
        es=list(es)
        card([E[p] for p in es if p not in fixed],k-sum(fixed.get(p,False) for p in es),lower)
    edgecard(pairs,budget,False)
    edgecard(C(H,2),58 if d==6 else 47,True)
    edgecard(C(H,2),cap(len(H)),False)
    for i in V:
        edgecard([p for p in pairs if i in p],d,True)
    for i in H:
        edgecard([p for p in C(H,2) if i in p],len(H)-13,True)
    for x,y in zip(H,H[1:]):
        prefix=None
        for j in range(d):
            a,b=E[j,x],E[j,y]
            cond=[-prefix] if prefix else []
            CNF.append(cond+[a,-b])
            top+=1
            CNF.extend([cond+[-a,-b,top],cond+[a,b,top]])
            prefix=top
    for size,blue in ((5,False),(6,True)):
        for A in C(V,size):
            ps=list(C(A,2))
            if any(p in fixed and fixed[p]!=blue for p in ps): continue
            CNF.append([(-1 if blue else 1)*E[p] for p in ps if p not in fixed])
    # Exact red and blue common-neighborhood bounds for subsets of U;
    # enforce unions themselves, rather than only sum(q_j).
    for t in range(1,min(4,d)+1):
        for T in C(range(d),t):
            if any(u.has_edge(i,j) for i,j in C(T,2)): continue
            cR=sum(all(not u.has_edge(i,j) for i in T) for j in range(d) if j not in T)
            ys=[]
            for x in H:
                top+=1
                ys.append(top)
                CNF.append([-top]+[E[j,x] for j in T])
            card(ys,len(H)+cR-upper[4-t],True)
    return E,fixed,CNF

def order_test(B,seconds):
    n=25
    E={p:i for i,p in enumerate(C(range(n),2),1)}
    def lt(i,j): return E[i,j] if i<j else -E[j,i]
    CNF=[]
    for a,b,c in C(range(n),3):
        x,y,z=E[a,b],E[b,c],E[a,c]
        CNF.extend(([-x,-y,z],[x,y,-z]))
    adj=[set() for _ in range(n)]
    for i,j in B:
        adj[i].add(j)
        adj[j].add(i)
    deadline=monotonic()+seconds
    with Solver(name="g4",bootstrap_with=CNF,with_proof=True) as s:
        while monotonic()<deadline:
            ans=timed(s,deadline-monotonic())
            if ans is not True: return str(ans),None
            pos=set(s.get_model())
            order=sorted(range(n),key=lambda i:sum(lt(j,i) in pos for j in range(n) if i!=j))
            rank={v:i for i,v in enumerate(order)}
            cuts=[]
            for f in order:
                L=sorted((x for x in adj[f] if rank[x]<rank[f]),key=rank.__getitem__)
                for k,b in enumerate(L[1:],1):
                    for e in adj[b]:
                        if not rank[b]<rank[e]<rank[f]: continue
                        for c in adj[e]:
                            if not rank[b]<rank[c]<rank[e]: continue
                            for d in adj[c]:
                                if rank[c]<rank[d]<rank[e]:
                                    for a in L[:k]:
                                        cuts.append([-lt(a,b),-lt(b,c),-lt(c,d),-lt(d,e),-lt(e,f)])
            if not cuts:
                m=sum(1<<t for t,(i,j) in enumerate(C(order,2)) if tuple(sorted((i,j))) not in B)
                assert audit(25,m)==(0,0)
                return "SAT",m
            s.append_formula(cuts)
    return "budget",None

model=None
coverage={}
for budget in (87,88,89,90):
    if model is not None or monotonic()>start+246: break
    ds=[6] if budget==87 else [6,7]
    summary=Counter()
    total=0
    for d in ds:
        if model is not None or monotonic()>start+246: break
        for i,u in skeletons(budget,d):
            if model is not None or monotonic()>start+246: break
            total+=1
            E,fixed,CNF=glue(u,budget)
            with Solver(name="g4",bootstrap_with=CNF,with_proof=True) as s:
                ans=timed(s,min(28 if budget==87 else 4,start+253-monotonic()))
                summary["unordered "+str(ans)]+=1
                if ans is False:
                    checked=replay(CNF,s.get_proof(),min(start+256,monotonic()+6))
                    summary["RUP "+str(checked)]+=1
                if ans is True:
                    positive=set(s.get_model())
                    B={p for p,v in E.items() if fixed.get(p,v in positive)}
                    assert len(B)<=budget
                    result,model=order_test(B,min(7,start+257-monotonic()))
                    summary["order "+result]+=1
                if budget==87:
                    print("87-edge case",i,"blue U mask",
                          hex(sum(1<<t for t,p in enumerate(C(range(d),2)) if u.has_edge(*p))),
                          "unordered",ans,flush=True)
    coverage[budget]=dict(summary)
    print("edge budget",budget,"types attempted",total,"outcomes",coverage[budget],flush=True)

if model is not None:
    # Proceed to 26 without freezing the 25-vertex model. A positive
    # result here would contradict the separate edge-incidence bound.
    n=26
    E={p:v for v,p in enumerate(C(range(n),2),1)}
    CNF=[[E[p] for p in C(A,2)] for A in C(range(n),5)]
    L=R=E
    top=len(E)
    for k in range(3,7):
        U,W={},{}
        for (i,j),e in E.items():
            if j-i+1<k: continue
            for D,T in ((U,[R[h,j] for h in range(i+1,j) if (h,j) in R]),
                        (W,[L[i,h] for h in range(i+1,j) if (i,h) in L])):
                top+=1
                D[i,j]=top
                CNF.extend(([-top,e],[-top,*T]))
                CNF.extend([top,-e,-x] for x in T)
        L,R=U,W
    CNF.extend([-v] for v in L.values())
    with Solver(name="g4",bootstrap_with=CNF,with_proof=True) as s:
        ans=timed(s,max(1,min(35,start+282-monotonic())))
        print("unrestricted 26",ans,flush=True)
        if ans is True:
            pos=set(s.get_model())
            assert audit(26,sum(1<<(v-1) for v in E.values() if v not in pos))==(0,0)
print("elapsed",round(monotonic()-start,1),flush=True)
```
