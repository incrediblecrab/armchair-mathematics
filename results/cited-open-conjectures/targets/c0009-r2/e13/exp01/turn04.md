```python
from itertools import combinations
from time import monotonic
from threading import Timer
from math import comb
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
import networkx as nx

# Work with ordered occurrences of X, not separate chains of 5s and 6s.
# One incremental instance therefore handles all 126 refinements of every
# seed. Use relative order of individual occurrences rather than positions.
start = monotonic()
G = nx.from_graph6_bytes(b"GhI[aS")
T = [0]*5 + [1]*5 + [2]*5 + [3]*5 + [8]*8 + [4]*2 + [7]*2
n = len(T)
I = {c:[i for i in range(n) if T[i]==c] for c in set(T)}
pool = IDPool()
true = pool.id()
clauses = [[true]]
def put(*ls):
    if true in ls:
        return
    q = list(dict.fromkeys(l for l in ls if l != -true))
    if any(-l in q for l in q):
        return
    clauses.append(q)

label5 = {i:pool.id() for i in I[8]}
for enc in (CardEnc.atleast,CardEnc.atmost):
    clauses.extend(enc(lits=list(label5.values()), bound=3 if enc==CardEnc.atleast else 4,
                       vpool=pool,encoding=EncType.seqcounter).clauses)
def red(i,j):
    a,b=T[i],T[j]
    if b==8 and a!=8:
        return red(j,i)
    if a==8:
        if b==4: return -label5[i]
        if b==7: return label5[i]
        a=5
        if b==8:b=5
    return -true if G.has_edge(a,b) else true

order = {}
for i,j in combinations(range(n),2):
    order[i,j]=true if T[i]==T[j] else pool.id()
    order[j,i]=-order[i,j]
for i,j,k in combinations(range(n),3):
    put(-order[i,j],-order[j,k], order[i,k])
    put( order[i,j], order[j,k],-order[i,k])
# Compare the binary clique projection with its reflection by choosing
# canonical seeds below. The other occurrences have no gap restrictions.

# rho(u,v) bounds the longest inward red walk starting at u in the
# closed interval with endpoints u and v. Only potentially red pairs need
# variables: they suffice for all steps of every forbidden traversal.
E = [(i,j) for i in range(n) for j in range(n) if i!=j and red(i,j)!=-true]
Q = {}
for i,j in E:
    Q[i,j,2]=red(i,j)
    for t in range(3,14):
        Q[i,j,t]=pool.id()
        put(-Q[i,j,t],Q[i,j,t-1])
    Q[i,j,14]=-true
# On an actual red edge the two endpoint-interval ranks differ by at
# most one (each is the max of a skip and one plus the opposite skip).
for i,j in E:
    for t in range(4,14):
        put(-Q[i,j,t],Q[j,i,t-1])

# A betweenness gate is shared by all rank thresholds. Propagate both
# extension across the red outer edge and skipping at the same endpoint.
for i,j in combinations(range(n),2):
    if red(i,j)==-true: continue
    for k in range(n):
        if k==i or k==j: continue
        rik,rjk=red(i,k),red(j,k)
        if rik==rjk==-true: continue
        a,b=order[i,k],order[k,j]
        if a==-b: continue
        if a==b: between=true
        elif a==true: between=b
        elif a==-true: between=-b
        elif b==true: between=a
        elif b==-true: between=-a
        else:
            between=pool.id()
            put(-a,-b,between);put(a,b,between)
        cond=pool.id()
        put(-between,-red(i,j),cond)
        for u,v,r in ((i,j,rik),(j,i,rjk)):
            if r==-true:continue
            for t in range(2,14):
                put(-cond,-Q[u,k,t],Q[v,u,t+1])
                if t>=3:
                    put(-cond,-Q[u,k,t],Q[u,v,t])

# Two complete 13-cliques (1,X) and (2,X). For each ordered pair in
# either clique, its rank is at least the number of clique vertices in
# the interval. Within one type this gives seed-independent units.
for c,ii in I.items():
    for h,u in enumerate(ii):
        for j in range(h+1,len(ii)):
            v=ii[j];t=j-h+1
            put(Q[u,v,t]);put(Q[v,u,t])

S=[]
for w1 in combinations(range(13),5):
    s=''.join('1' if j in w1 else 'X' for j in range(13))
    if s<=s[::-1]:S.append(s)
assert len(S)==651 and comb(8,3)+comb(8,4)==126
# Start with a maximally interleaved seed, complementary to the three
# previously closed splits; rotate through markedly different run counts.
S.sort(key=lambda s:(-sum(a!=b for a,b in zip(s,s[1:])),s))
def seed_assumptions(s):
    xi=iter(I[8]);oi=iter(I[1])
    q=[next(oi) if c=='1' else next(xi) for c in s]
    ls=[order[i,j] for i,j in zip(q,q[1:])]
    for a,i in enumerate(q):
        for b in range(a+1,13):
            j=q[b];t=b-a+1
            ls.extend([Q[i,j,t],Q[j,i,t]])
    return list(dict.fromkeys(l for l in ls if l!=true))

def verify(w):
    assert [w.count(i) for i in range(8)] in ([5,5,5,5,2,k,8-k,2] for k in (3,4))
    blue=lambda i,j:G.has_edge(w[i],w[j])
    lo=[[1]*n for _ in w];hi=[[1]*n for _ in w]
    for d in range(1,n):
        for i in range(n-d):
            j=i+d
            lo[i][j]=max((1+hi[i+1][h] for h in range(i+1,j+1) if not blue(i,h)),default=1)
            hi[i][j]=max((1+lo[h][j-1] for h in range(i,j) if not blue(h,j)),default=1)
    rr=max(map(max,lo)),max(map(max,hi))
    tri=sum(blue(i,j) and blue(i,k) and blue(j,k) for i,j,k in combinations(range(n),3))
    print("WITNESS",''.join(map(str,w)),"least/greatest ranks",rr,"blue triangles",tri,"/4960",flush=True)
    assert max(rr)<=13 and tri==0

print("order/rank SAT:",pool.top,"variables",len(clauses),"clauses",flush=True)
with Solver(name='cadical195',bootstrap_with=clauses) as sol:
    del clauses
    closed=[];unknown=[];found=False
    for s in S:
        if monotonic()-start>235: break
        # A conflict limit is not an UNSAT result.
        sol.conf_budget(18000)
        res=sol.solve_limited(assumptions=seed_assumptions(s))
        if res is True:
            pos=set(x for x in sol.get_model() if x>0)
            val=lambda l:(l in pos if l>0 else -l not in pos)
            perm=sorted(range(n),key=lambda j:sum(val(order[i,j]) for i in range(n) if i!=j))
            w=[T[i] if T[i]!=8 else 5 if val(label5[i]) else 6 for i in perm]
            verify(w);found=True;break
        if res is False:
            closed.append(s)
        else:
            unknown.append(s)
        if len(closed)+len(unknown)<=4 or (len(closed)+len(unknown))%25==0:
            print("seed",s,"status",res,"closed",len(closed),"cutoffs",len(unknown),
                  "seconds",round(monotonic()-start,1),flush=True)
    print("joint-profile UNSAT splits",len(closed),"solver cutoffs",len(unknown),
          "untested",651-len(closed)-len(unknown)-int(found),"stats",sol.accum_stats(),flush=True)
    if closed:print("closed seeds",','.join(closed),flush=True)
```
