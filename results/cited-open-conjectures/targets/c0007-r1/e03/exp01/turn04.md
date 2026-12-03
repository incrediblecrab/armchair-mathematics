```python
from itertools import combinations as C
from functools import lru_cache
from collections import Counter
import networkx as nx
import numpy as np
from scipy.optimize import linprog

# Lower bounds needed for red neighbourhoods of the endpoints.
# n>=11 in a triangle-free red graph forces a shortest odd cycle:
# otherwise one bipartition class is a blue K6. Such a cycle has
# degree sum <=2n, and all other vertices have red degree <=5.
def cap(n):
    return sum(max(n-i,0) for i in range(1,5))

def pairs(n):
    return n*(n-1)//2

def ceildiv(x,y):
    return -((-x)//y)

N = {1:0, 2:5, 3:12, 4:18}  # N[4] independently rechecked below
L = {(2,n):pairs(n) for n in range(6)}
for n in range(13):
    ub = min(n*n//4, 5*n//2)
    if n > 10:
        ub = min(ub, (2*n+5*(n-5))//2)
    L[3,n] = pairs(n)-ub
assert L[3,12]==37 and 13*7>2*cap(13)

atlas = {d:[] for d in range(8)}
for gid,G in enumerate(nx.graph_atlas_g()):
    d = len(G)
    masks = tuple(sum(1<<j for j in G[i]) for i in range(d))
    full = (1<<d)-1
    redcl = tuple(s for s in range(1,1<<d)
                  if not any((s>>i)&1 and s&masks[i] for i in range(d)))
    blue5 = any(all(masks[i]>>j&1 for i,j in C(t,2)) for t in C(range(d),5))
    if not blue5:
        atlas[d].append((gid,masks,redcl,G.number_of_edges()))

@lru_cache(None)
def profiles(gid,d,k):
    _,adj,cl,h = next(t for t in atlas[d] if t[0]==gid)
    full = (1<<d)-1
    # A vertex of R cannot be red to a red (k-1)-clique in H.
    good = tuple(m for m in range(1<<d)
                 if not any(s.bit_count()==k-1 and not (s&m) for s in cl))
    constraints = []
    for s in cl:
        sz = s.bit_count()
        if sz>=k:
            continue
        union = s
        for i in range(d):
            if s>>i&1:
                union |= adj[i]
        common_H = (full & ~union).bit_count()
        constraints.append((s,sz,common_H))
    return good,constraints

# A checked lower bound for each LP, not a floating-point certificate.
# All variables are nonnegative; all have explicit finite upper bounds.
# Any nonpositive multipliers for A x <= b and any multiplier for
# sum(t_M)=r give a valid lower bound after paying for residuals.
def exact_dual(A,b,c,equality,r,upper,res):
    scale=100000
    y=np.minimum(0,np.rint(res.ineqlin.marginals*scale).astype(np.int64))
    z=int(round(res.eqlin.marginals[0]*scale))
    rem=c*scale-y@A-z*equality
    numer=int(y@b)+z*r+int(np.minimum(rem,0)@upper)
    return ceildiv(numer,scale)

def local(n,k,d,delta,entry,endpoint=False,prefix=0):
    gid,adj,cl,h=entry
    if any(s.bit_count()>=k for s in cl):
        return None
    r=n-1-d
    if r>N[k-1]:
        return None
    good,conditions=profiles(gid,d,k)
    q0=L[k-1,r]
    # q=e_blue(R), t_M=# vertices red to the root and blue precisely
    # to M in H. The last variable is q.
    sizes=np.array([m.bit_count() for m in good]+[0],dtype=np.int64)
    A=[]; b=[]
    def row(coeff,rhs):
        A.append(coeff)
        b.append(rhs)
    for s,sz,hcommon in conditions:
        if sz==k-1:
            continue
        lim=N[k-sz]
        if sz==1:
            lim=min(lim,n-1-delta)
        if hcommon>lim:
            return None
        row([int(not (m&s)) for m in good]+[0],lim-hcommon)
    row([0]*len(good)+[-1],-q0)
    row([0]*len(good)+[1],cap(r))
    # Degree of each vertex of R internally, using both the minimum
    # degree of the whole graph and the red clique bound inside R.
    internal_min=max(0,r-1-N[k-2])
    row([max(internal_min,delta-m.bit_count()) for m in good]+[-2],0)

    # For endpoint 25, its first a-1 vertices P are contained in R.
    # After removing the first edge of each row, last edge of each
    # column, first edge of each row, and last edge of each column,
    # no edge survives. A row selected in pass 3 starts an AP4.
    # Thus |T(P)| >= e(P)-(p-1)-(p-2)-(p-4). Each vertex j of H
    # has at most one blue neighbour in T(P), since two would give
    # x,j,b,e,c,d. Consequently for every U subset of H at most
    # |U| vertices of T(P) have a blue neighbour in U.
    if endpoint and prefix:
        p=prefix
        T=max(0,L[k-1,p]-sum(max(p-j,0) for j in (1,2,4)))
        for u in range(1,1<<d):
            need=T-u.bit_count()
            if need>0:
                row([-int(not (u&m)) for m in good]+[0],-need)
    A=np.array(A,dtype=np.int64)
    b=np.array(b,dtype=np.int64)
    eq=np.array([1]*len(good)+[0],dtype=np.int64)
    c=sizes.copy()
    c[-1]=1
    upper=np.array([r]*len(good)+[cap(r)],dtype=np.int64)

    # An artificial nonnegative slack makes infeasibility certifiable
    # by the same rational lower-bound routine. Its optimum is zero
    # exactly when the original system is feasible.
    def minimum(cost):
        res=linprog(cost,A_ub=A,b_ub=b,A_eq=[eq],b_eq=[r],method="highs")
        if res.success:
            return exact_dual(A,b,cost,eq,r,upper,res)
        assert res.status==2, res.message
        A1=np.column_stack([A,-np.ones(len(A),dtype=np.int64)])
        c1=np.array([0]*len(c)+[1],dtype=np.int64)
        eq1=np.append(eq,0)
        res=linprog(c1,A_ub=A1,b_ub=b,A_eq=[eq1],b_eq=[r],method="highs")
        assert res.success
        # A feasible relaxed assignment exists with slack <= 1000.
        # Positive rational bound, rounded up, certifies infeasibility
        # for the integer profiles at slack zero.
        assert exact_dual(A1,b,c1,eq1,r,np.append(upper,1000),res)>0
        return None
    val=minimum(c)
    return None if val is None else d+h+val

def graph_lower(n,k):
    if n==0:
        return 0,[]
    lo=max(0,n-1-N[k-1])
    hi=min(n-1,2*cap(n)//n)
    assert hi<=7
    out=[]
    for d in range(lo,hi+1):
        for ent in atlas[d]:
            v=local(n,k,d,d,ent)
            if v is not None:
                out.append((max(v,ceildiv(n*d,2)),d,ent[0]))
    return min((v for v,_,_ in out),default=cap(n)+1),out

for n in range(20):
    bound,rows=graph_lower(n,4)
    if n:
        bound=max(bound,ceildiv(n*L[4,n-1],n-2)) if n>2 else bound
    L[4,n]=bound
    if n>=12:
        print("K4-free red neighbourhood",n,"blue lower",bound,"cap",cap(n),
              "possible minimum-degree types",dict(Counter(d for v,d,_ in rows if v<=cap(n))),
              flush=True)
assert L[4,19]>cap(19)
bound,rows=graph_lower(25,5)
print("25 blue lower from exact duals",bound,"surviving types by edge budget",
      [(e,dict(Counter(d for v,d,_ in rows if v<=e))) for e in range(bound,91)],
      flush=True)

# For the largest remaining a, all possible degrees of 25 are <=7.
# Test all orders of its blue neighbours: H-a cannot contain AP4,
# and the full H followed by 25 cannot contain AP6.
from itertools import permutations
def can_order(adj):
    d=len(adj)
    for order in permutations(range(d)):
        def B(i,j):
            return adj[order[i]]>>order[j]&1
        if any(B(i,l) and B(j,l) and B(j,k)
               for i,j,k,l in C(range(1,d),4)):
            continue
        if any(B(i,f) and B(b,f) and B(b,e) and B(c,e) and B(c,t)
               for i,b,c,t,e,f in C(range(d),6)):
            continue
        return True
    return False

for a in (19,18):
    p=a-1
    bounds=[]
    for d in range(6,26-a):
        for ent in atlas[d]:
            v=local(25,5,d,6,ent,endpoint=True,prefix=p)
            if v is not None and v<=90 and can_order(ent[1]):
                bounds.append((v,d,ent[0]))
    print("case",a,"prefix",p,"certified AP4-start lower",
          max(0,L[4,p]-3*p+7),"surviving endpoint types",
          dict(Counter((v,d) for v,d,_ in bounds)),
          "atlas IDs at minimum bound",[g for v,d,g in bounds
                                       if v==min(b[0] for b in bounds)],flush=True)
```
