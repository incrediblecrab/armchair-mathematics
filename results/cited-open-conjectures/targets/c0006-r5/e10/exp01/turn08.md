```python
from itertools import combinations, combinations_with_replacement, permutations
from time import monotonic
from threading import Timer
from pysat.solvers import Solver

# Project five-path covers by shortening chains AT THEIR ENDS, retaining
# their distinguished Q vertices. No canonical-minimum-cover assumption
# is made on a projection. Thus feasibility is downward closed in the
# five sorted lengths, even though the Q's need not occur in chain order.
start = monotonic()
def le(p,q):
    return all(a<=b for a,b in zip(p,q))

targets = [p for p in combinations_with_replacement(range(1,11),5)
           if sum(p)==28 and p[-1]+p[-2]<=15]
print("28-vertex five-path length profiles after two-path bounds:",len(targets),flush=True)

def test(p,seconds):
    n=sum(p)
    V=range(n)
    chains=[list(range(sum(p[:k]),sum(p[:k+1]))) for k in range(5)]
    cr={i:(k,r) for k,ch in enumerate(chains) for r,i in enumerate(ch,1)}
    with Solver(name="g4") as s:
        add=s.add_clause
        top=0
        def var():
            nonlocal top
            top+=1
            return top
        def one(xs):
            add(xs)
            for x,y in combinations(xs,2): add([-x,-y])

        O,E,D,B,P,T,C,F,U,W=({} for _ in range(10))
        for i,j in combinations(V,2):
            v=var()
            O[i,j],O[j,i]=v,-v
            e=var()
            E[i,j]=E[j,i]=e
            if cr[i][0]==cr[j][0]: add([v])
            for a,b in ((i,j),(j,i)):
                for tab,col in ((D,e),(B,-e)):
                    x=tab[a,b]=var()
                    add([-x,O[a,b]]); add([-x,col]); add([x,-O[a,b],-col])
                for tab in (P,T,C,F,U,W): tab[a,b]=var()
        for i,j,k in combinations(V,3):
            add([-O[i,j],-O[j,k],O[i,k]])
            add([O[i,j],O[j,k],-O[i,k]])
        for k,ch in enumerate(chains):
            for i,j in zip(ch,ch[1:]): add([E[i,j]])
            for i,j in zip(ch,ch[5:]): add([-E[i,j]])
            if k and p[k]==p[k-1]:
                add([O[chains[k-1][0],ch[0]]])

        # Ordered buckets: gap0, q1, gap1, ..., q5, gap5.
        # Thresholds link these buckets monotonically to the total order.
        slot=[[var() for _ in range(11)] for i in V]
        ge=[[None]+[var() for _ in range(10)] for i in V]
        L=[var() for i in V]; R=[var() for i in V]; Q=[var() for i in V]
        for i in V:
            one(slot[i])
            one([L[i],R[i],Q[i]])
            for t,x in enumerate(slot[i]):
                role=Q[i] if t%2 else L[i] if t<=4 else R[i]
                add([-x,role])
                if t: add([-x,ge[i][t]])
                if t<10: add([-x,-ge[i][t+1]])
            for t in range(2,11): add([-ge[i][t],ge[i][t-1]])
        for t in range(1,11,2): one([slot[i][t] for i in V])
        for ch in chains:
            one([Q[i] for i in ch])
            for r,i in enumerate(ch):
                for j in ch[:r]: add([-Q[i],L[j]])
                for j in ch[r+1:]: add([-Q[i],R[j]])
        for i,j in permutations(V,2):
            add([-D[i,j],L[i],R[j]])
            for t in range(1,11):
                add([-O[i,j],-ge[i][t],ge[j][t]])

        # On Q+x the only non-clique edges of the ordered AP6 are the
        # one or two incident to x in its gap. At least one must be red.
        adj=[[var() for _ in range(5)] for i in V]
        for i in V:
            for k in range(5):
                add([-slot[i][2*k+1],-adj[i][k]])
                for j in V:
                    if i==j: continue
                    a=slot[j][2*k+1]; b=adj[i][k]; e=E[i,j]
                    add([-a,-b,e]); add([-a,b,-e])
            for g,arms in enumerate(((4,),(3,4),(2,3),(2,),(1,2),(0,1))):
                add([-slot[i][2*g]]+[adj[i][k] for k in arms])

        # Exact forbidden-copy constraints in the unknown total order.
        # The two arms meet at the middle blue edge; the increasing red
        # path is split into two and three edges, with its closure red.
        for i,j,k in permutations(V,3):
            add([-D[i,j],-D[j,k],P[i,k]])
            add([-P[i,j],-D[j,k],T[i,k]])
            add([-P[i,j],-T[j,k],-E[i,k]])
            add([-O[i,j],-B[i,k],-B[j,k],C[j,k]])
            add([-O[j,k],-B[i,j],-B[i,k],F[i,k]])
            add([-C[i,k],-O[j,k],U[i,j]])
            add([-F[j,k],-O[i,j],W[i,k]])
        for i,j in permutations(V,2): add([-U[i,j],-B[i,j],-W[i,j]])

        # On the complement of any whole m-path (m>=6) the maximum
        # red path has at most 15-m vertices by the two-path exclusions.
        for omit,h in [(None,10)]+[(k,15-m) for k,m in enumerate(p) if m>=6]:
            sub=[i for i in V if cr[i][0]!=omit]
            rank={(i,t):var() for i in sub for t in range(2,h+1)}
            for i in sub:
                k,r=cr[i]
                if r>h or p[k]>h: return False
                for t in range(2,h+1):
                    if t<=r: add([rank[i,t]])
                    if t>h-p[k]+r: add([-rank[i,t]])
                    if t>2: add([-rank[i,t],rank[i,t-1]])
            for i,j in permutations(sub,2):
                d=D[i,j]
                add([-d,rank[j,2]]); add([-d,-rank[i,h]])
                for t in range(2,h): add([-d,-rank[i,t],rank[j,t+1]])

        timer=Timer(max(.05,min(seconds,265+start-monotonic())),s.interrupt)
        timer.daemon=True; timer.start()
        try:
            ans=s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel(); timer.join(); s.clear_interrupt()
        if ans is True:
            M=set(s.get_model())
            order=sorted(V,key=lambda j:sum(O[i,j] in M for i in V if i!=j))
            pos={i:j for j,i in enumerate(order)}
            red={(a,b) for a,b in combinations(V,2) if E[order[a],order[b]] in M}
            qpos=sorted(pos[i] for i in V if Q[i] in M)
            assert len(qpos)==5 and all(e not in red for e in combinations(qpos,2))
            assert all((pos[i],pos[j]) in red for ch in chains for i,j in zip(ch,ch[1:]))
            nr=nb=nt=0
            for a,b,c,d,e,f in combinations(V,6):
                nt+=1
                nr+=all(x in red for x in ((a,b),(b,c),(c,d),(d,e),(e,f),(a,f)))
                nb+=all(x not in red for x in ((a,f),(b,f),(b,e),(c,e),(c,d)))
            assert nr==nb==0
            if n==28:
                assert nt==376740
                print("COUNTEREXAMPLE",p,"Q",[i+1 for i in qpos],
                      "subsets/red MC6/blue AP6",nt,nr,nb,
                      "one-based red edges",[(i+1,j+1) for i,j in sorted(red)],flush=True)
                raise SystemExit
        return ans

pool=[p for p in combinations_with_replacement(range(1,11),5)
      if 12<=sum(p)<=28 and any(le(p,t) for t in targets)]
sat=set(); bad=set(); unknown=set()
# Try the common long-chain projections first, then choose the next
# projection by how many still-live full profiles its exclusion would cut.
seeds=[(1,1,6,6,6),(1,1,5,6,7),(1,1,5,5,8),(1,1,4,5,10),
       (1,1,5,5,9),(1,1,5,7,7),(1,5,5,5,7),(5,5,5,5,5)]
while monotonic()-start<261:
    live=[t for t in targets if not any(le(b,t) for b in bad)]
    if not live: break
    choices=[p for p in pool if p not in unknown and not any(le(p,a) for a in sat)
             and not any(le(b,p) for b in bad) and any(le(p,t) for t in live)]
    if not choices: break
    q=next((x for x in seeds if x in choices),None)
    if q is None:
        def score(p):
            hits=sum(le(p,t) for t in live)
            # Prefer broadcasting a decisive small projection, but don't
            # spend all the time proving feasibility of tiny subinstances.
            return hits/(1+abs(sum(p)-20))**.7, -abs(p[2]-5),sum(p)
        q=max(choices,key=score)
    ans=test(q,11 if sum(q)<23 else 15)
    (sat if ans is True else bad if ans is False else unknown).add(q)
    print("anchored projection",q,ans,"seconds",round(monotonic()-start,1),flush=True)
print("minimal excluded projections",
      sorted(b for b in bad if not any(a!=b and le(a,b) for a in bad)),
      "full profiles still open",sum(not any(le(b,t) for b in bad) for t in targets),
      "of",len(targets),flush=True)
```
