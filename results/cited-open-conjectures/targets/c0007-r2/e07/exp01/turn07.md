```python
from itertools import combinations
from collections import Counter, defaultdict
from functools import lru_cache

# A fresh exhaustive projection of the disjoint-12 branch at 210.
# W and V are triangle-free 12-sides and z is the remaining vertex.
# A=N_red(z) intersect W, B=N_red(z) intersect V. For a red edge xy
# inside A, its two rows of missing cross edges must cover the red graph
# on B (otherwise there is a K5 through z). Use EXACT vertex-cover
# numbers of induced subsets, plus the per-row degree budgets.
R=[0x55295ebbc1a0570,0x55295ebbc1e0570,0x55295ebbc1e0470,
   0x24c607cfae1c01f0,0x5aa8aaafc156780]
import networkx as nx
ALL=(1<<12)-1
sides=[]
for m in R:
    E=[q for j,q in enumerate(combinations(range(12),2)) if m>>j&1]
    d=[sum(x in q for q in E) for x in range(12)]
    G=nx.Graph(); G.add_nodes_from(range(12)); G.add_edges_from(E)
    auto=list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    adj=[sum(1<<y for y in G[x]) for x in G]
    alpha=[0]*4096
    for A in range(1,4096):
        bit=A&-A; x=bit.bit_length()-1
        alpha[A]=max(alpha[A^bit],1+alpha[(A^bit)&~adj[x]])
    assert alpha[-1]==5
    reps={}
    for A in range(4096):
        if A in reps: continue
        for p in auto:
            img=sum(1<<p[x] for x in range(12) if A>>x&1)
            reps[img]=A
    alist=[(A,A.bit_count(),A.bit_count()-alpha[A],list(reps.values()).count(A))
           for A in sorted(set(reps.values())) if 4<=A.bit_count()<=12]
    sides.append((E,d,alist))
print("apex-subset orbits per side (size >=4)",[len(s[2]) for s in sides],flush=True)

@lru_cache(None)
def local(i,A,D,tau,pivot):
    E,d,_=sides[i]
    # miss[x] = d_side(x)+1_A(x)-5+deficit[x].
    base=[d[x]+(A>>x&1)-5 for x in range(12)]
    need=[max(0,-k) for k in base]
    if sum(need)>D: return False
    req=[(u,v,tau-base[u]-base[v]) for u,v in E if A>>u&1 and A>>v&1]
    def search(arr,fixed):
        if sum(arr)>D: return False
        uns=[(k-arr[u]-arr[v],u,v) for u,v,k in req if arr[u]+arr[v]<k]
        if not uns: return True
        h,u,v=max(uns)
        for j in range(h+1):
            if (j and u in fixed) or (h-j and v in fixed): continue
            z=arr.copy(); z[u]+=j; z[v]+=h-j
            if search(z,fixed): return True
        return False
    # Both sides contain a red pair with zero cross misses. On V the
    # pair is the original regular pair; on W it exposes all V and
    # must not see z in common.
    for u,v in E:
        if base[u]+need[u] or base[v]+need[v]: continue
        if pivot and (need[u] or need[v]): continue
        if not pivot and (A>>u&1) and (A>>v&1): continue
        if search(need,{u,v}): return True
    return False

survivors=[]
for i,m in enumerate(R):
    for j,n in enumerate(R):
        good=Counter(); labelled=0
        groups=defaultdict(list)
        for B,b,tb,mult in sides[j][2]:
            groups[b,tb].append((B,mult))
        for A,a,ta,ma in sides[i][2]:
            for (b,tb),Bs in groups.items():
                dz=17-a-b
                if not 0<=dz<=5: continue
                # Cross-blue count equals e(W)+e(V)-49-dz.
                dw=n.bit_count()-m.bit_count()-6+b
                dv=m.bit_count()-n.bit_count()-6+a
                if min(dw,dv)<0 or dw+dv+dz!=5: continue
                if not local(i,A,dw,tb,False): continue
                for B,mb in Bs:
                    if not local(j,B,dv,ta,True): continue
                    good[a,b,ta,tb]+=1; labelled+=ma*mb
                    survivors.append((i,j,A,B,dw,dv))
        print("double12",i,j,"apex subset-pair orbits",sum(good.values()),
              "labelled",labelled,"signatures",sorted(good.items()),flush=True)
print("total projected survivors",len(survivors),flush=True)

# Direct exact check of the remaining cross matrices. List all missing
# rows with feasible sizes. Enforce K5 via vertex-cover masks rather
# than one CNF clause per potential K5. Order is relaxed only, never
# assumed to be the order of the structural labels.
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc
from threading import Timer
from time import monotonic

def check(case):
    i,j,A,B,dw,dv=case
    p=IDPool(); x=[[p.id() for _ in range(12)] for _ in range(12)]
    cnf=[]
    def card(L,k,lower,guard=()):
        if k<=0 if lower else k>=len(L): return
        if k>len(L) if lower else k<0: cnf.append(list(guard)); return
        cnf.extend([*guard,*c] for c in (CardEnc.atleast if lower else CardEnc.atmost)(L,bound=k,vpool=p).clauses)
    tot=R[i].bit_count()+R[j].bit_count()-49-(17-A.bit_count()-B.bit_count())
    L=sum(x,[]); card(L,tot,True); card(L,tot,False)
    for side,subset,mat,pivot in ((i,A,x,False),(j,B,list(zip(*x)),True)):
        E,d,_=sides[side]
        for u in range(12): card(mat[u],d[u]+(subset>>u&1)-5,True)
        choices=[]
        for u,v in E:
            if pivot:
                if d[u]+(subset>>u&1)!=5 or d[v]+(subset>>v&1)!=5: continue
            elif (subset>>u&1) and (subset>>v&1): continue
            t=p.id(); choices.append(t)
            for k in (*mat[u],*mat[v]): cnf.append([-t,-k])
        cnf.append(choices)
    for a,b in sides[i][0]:
        if not(A>>a&1 and A>>b&1): continue
        for c,d in sides[j][0]:
            if B>>c&1 and B>>d&1: cnf.append([x[a][c],x[a][d],x[b][c],x[b][d]])
    with Solver(name="g4",bootstrap_with=cnf,with_proof=True) as s:
        clock=Timer(2,s.interrupt); clock.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: clock.cancel(); clock.join()
        if ans is not False: return ("SAT-relax" if ans else "UNKNOWN"),0
        proof=s.get_proof()
    with Solver(name="m22",bootstrap_with=cnf) as ck:
        n=0
        for ln in proof:
            if ln.startswith("d"): continue
            c=list(map(int,ln.split())); assert c.pop()==0
            assert not ck.propagate(assumptions=[-u for u in c])[0]
            ck.add_clause(c); n+=1
        assert not ck.propagate()[0]
    return "RUP-UNSAT",n

start=monotonic()
status=Counter(); nadd=0; other=[]
for case in survivors:
    if monotonic()-start>165: break
    ans,n=check(case); status[ans]+=1; nadd+=n
    if ans!="RUP-UNSAT" and len(other)<10: other.append(case)
print("exact cross leaves",dict(status),"unchecked",len(survivors)-sum(status.values()),
      "checked additions",nadd,"first unclosed tested cases",other,flush=True)
```
