```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from math import comb
import networkx as nx
from pysat.solvers import Solver
from threading import Timer

start = monotonic()
N = 25
def cap(n):
    return comb(n,2) if n<=5 else 4*n-10
def ceildiv(x,y): return -(-x//y)

# F[a,b][n] is a proved LOWER bound on the number of blue edges
# with independence number <=a, blue clique number <=b and no AP6.
# Missing orders, up to 25, are proved impossible. A feasible local
# relaxation is never treated as an actual graph.
F = {(0,b):[0] for b in range(6)}
F.update({(a,0):[0] for a in range(5)})
M = lambda a,b: len(F[max(0,a),max(0,b)])-1
byd = [[] for _ in range(8)]
for u in nx.graph_atlas_g():
    d = len(u)
    if d>7: continue
    E = [sum(1<<j for j in u[i]) for i in range(d)]
    allv = (1<<d)-1
    subsets = []
    for T in range(1,1<<d):
        ids = tuple(j for j in range(d) if T>>j&1)
        r = sum((T & E[j]).bit_count() for j in ids)//2
        commonR,commonB = allv^T,allv^T
        for j in ids:
            commonR &= ~E[j]
            commonB &= E[j]
        incident = sum(u.degree(j) for j in ids)-r
        subsets.append((ids,r,incident,commonR.bit_count(),commonB.bit_count()))
    omega = max((len(t) for t,r,*_ in subsets if r==comb(len(t),2)),default=0)
    alpha = max((len(t) for t,r,*_ in subsets if not r),default=0)
    byd[d].append((u.number_of_edges(),tuple(x for _,x in sorted(u.degree())),alpha,omega,subsets))
for xs in byd: xs.sort(key=lambda x:x[0],reverse=True)

def possible(a,b,n,edges,table,details=False):
    # v has minimum blue degree d. U=N_blue(v); H consists of its
    # h=n-1-d red neighbors. q_j counts blue edges from j in U to H.
    # U has <=7 vertices by the staircase extremal bound, so the atlas
    # covers every possible U. Lower requirements on q are covered by
    # branching on a violated sum; all upper bounds prune monotonically.
    survivors = []
    for d in range(max(0,n-1-M(a-1,b)),min(2*edges//n,M(a,b-1),n-1)+1):
        h = n-1-d
        if d>7: raise AssertionError(d)
        loH = F[a-1,b][h]
        for ui,(eu,deg,alpha,omega,subs) in enumerate(byd[d]):
            if alpha>a or omega>=b or eu+d>cap(d+1): continue
            q0 = tuple(max(0,d-1-x) for x in deg)
            qcap = edges-loH-eu-d
            # 2e(H)+sum(q)>=h*d, while e(H)+sum(q)<=edges-eu-d.
            qcap = min(qcap,2*(edges-eu-d)-h*d)
            if sum(q0)>qcap: continue
            lows,ups = [],[]
            for T,eT,incident,cR,cB in subs:
                t = len(T)
                low,up = 0,t*h
                if eT==0:
                    low = max(low,h+cR-M(a-t,b))
                    if t>a: break
                if eT==comb(t,2):
                    if t>=b: break
                    up = min(up,(t-1)*h+M(a,b-t)-1-cB)
                # The induced graph H+T obeys the AP extremal bound.
                up = min(up,cap(h+t)-loH-eT)
                # Deleting T leaves >=table[n-t] edges.
                up = min(up,edges-table[n-t]-incident-t)
                # The complement of T in U and H+v leave H-degrees
                # only. Each q_j<=h, regardless of other choices.
                if low>up or sum(q0[j] for j in T)>up: break
                if low>sum(q0[j] for j in T): lows.append((T,low))
                if up<min(t*h,qcap): ups.append((T,up))
            else:
                @lru_cache(None)
                def rec(q):
                    if any(sum(q[j] for j in T)>up for T,up in ups): return False
                    best = ()
                    merit = -1
                    for T,k in lows:
                        gap = k-sum(q[j] for j in T)
                        if gap<=0: continue
                        if sum(q)+gap>qcap: return False
                        score = 8*gap-len(T)
                        if score>merit: best,merit=T,score
                    if not best: return True
                    for j in best:
                        if q[j]>=h: continue
                        z = list(q)
                        z[j]+=1
                        if rec(tuple(z)): return True
                    return False
                ok = rec(q0)
                rec.cache_clear()
                if ok:
                    if not details: return True
                    survivors.append((d,ui,eu))
    return survivors if details else False

for a in range(1,5):
    for b in range(1,6):
        table = [0]
        F[a,b] = table
        for n in range(1,N+1):
            # Summing the deletion bound over all n vertices.
            lo = ceildiv(n*table[-1],n-2) if n>=3 else 0
            lo = max(lo,ceildiv(n*max(0,n-1-M(a-1,b)),2))
            for edges in range(lo,cap(n)+1):
                if possible(a,b,n,edges,table):
                    table.append(edges)
                    break
            else:
                break
        print("alpha <=",a,"omega <=",b,"max possible order <=",len(table)-1,
              "last four (n,blue edge lower bound)",list(enumerate(table))[-4:],flush=True)

print("25-vertex local relaxation:",flush=True)
if M(4,5)>=25:
    for m in range(F[4,5][25],91):
        cases = possible(4,5,25,m,F[4,5],True)
        print("budget",m,"surviving U types by minimum blue degree",
              dict(Counter(d for d,_,_ in cases)),flush=True)
print("table time",round(monotonic()-start,1),flush=True)

# Use the computed hereditary bounds in the paper's inward-traversal
# SAT instance. Low-edge constraints are on whole ordered intervals,
# and include all vertices of the chosen interval, not just path edges.
from pysat.card import CardEnc,EncType
seed = int("9983f5ea77f533bddeeffbbbfdff5bfeaea5fbbdbffc2f377f7fffa1def2b8eefef8fff800",16)
def search(n,hint,deadline):
    E = {p:v for v,p in enumerate(combinations(range(n),2),1)}
    C = [[E[p] for p in combinations(A,2)] for A in combinations(range(n),5)]
    top = len(E)
    L = R = E
    for s in range(3,7):
        U,W = {},{}
        for (i,j),v in E.items():
            if j-i+1<s: continue
            for D,T in ((U,[R[h,j] for h in range(i+1,j) if (h,j) in R]),
                        (W,[L[i,h] for h in range(i+1,j) if (i,h) in L])):
                top+=1
                D[i,j]=top
                C.extend(([-top,v],[-top,*T]))
                C.extend([top,-v,-x] for x in T)
        L,R=U,W
    C.extend([-v] for v in L.values())
    def card(xs,k,lower,cond=()):
        nonlocal top
        if k<0 or k>len(xs):
            raise AssertionError((k,len(xs)))
        enc = (CardEnc.atleast if lower else CardEnc.atmost)(
            xs,bound=k,top_id=top,encoding=EncType.seqcounter)
        top = max(top,enc.nv)
        C.extend([*cond,*cl] for cl in enc.clauses)
    for i in range(n):
        card([E[min(i,j),max(i,j)] for j in range(n) if j!=i],
             max(0,n-1-M(3,5)),True)
    # A red clique of size a and a blue clique of size b are
    # independently mandatory in every interval longer than M(a-1,5)
    # and M(4,b-1), respectively.
    for width in range(7,n+1):
        for i in range(n-width+1):
            A = list(range(i,i+width))
            if width<=M(4,5) and width in (12,18,24,25):
                card([E[p] for p in combinations(A,2)],F[4,5][width],True)
        if 2<=width<=n and width==M(4,4)+1:
            for i in range(n-width+1):
                Ts = []
                for A in combinations(range(i,i+width),5):
                    top+=1
                    Ts.append(top)
                    C.extend([-top,E[p]] for p in combinations(A,2))
                C.append(Ts)
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as S:
        S.set_phases([-v if hint>>(v-1)&1 else v for v in E.values()])
        timer = Timer(max(.1,deadline-monotonic()),S.interrupt)
        timer.start()
        try: ans = S.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("unrestricted",n,ans,"conflicts",S.accum_stats()["conflicts"],flush=True)
        if ans is False:
            proof=S.get_proof()
            with Solver(name="m22",bootstrap_with=C) as ch:
                for num,line in enumerate(proof):
                    if monotonic()>start+283: break
                    if line.startswith("d"): continue
                    cl=list(map(int,line.split()))
                    assert cl.pop()==0
                    ok,_=ch.propagate(assumptions=[-x for x in cl])
                    if ok: break
                    if not cl:
                        print("RUP verified through empty clause",num+1,flush=True)
                        break
                    ch.add_clause(cl)
        if ans is True:
            pos = set(S.get_model())
            red = {p for p,v in E.items() if v not in pos}
            K=sum(all(p in red for p in combinations(A,2)) for A in combinations(range(n),5))
            P=sum(all(p not in red for p in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                  for a,b,c,d,e,f in combinations(range(n),6))
            m=sum(1<<(E[p]-1) for p in red)
            print("DIRECT",n,hex(m),K,"/",comb(n,5),P,"/",comb(n,6),flush=True)
            assert K==P==0
            return m
if M(4,5)>=25 and monotonic()<start+215:
    m=search(25,seed,min(start+242,monotonic()+120))
    if m is not None:
        oldred={p for t,p in enumerate(combinations(range(25),2)) if m>>t&1}
        hint=sum(1<<t for t,p in enumerate(combinations(range(26),2)) if p in oldred or p[1]==25)
        search(26,hint,start+276)
```
