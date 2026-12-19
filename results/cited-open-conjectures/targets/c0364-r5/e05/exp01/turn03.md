```python
import itertools as it
import time
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

# For the dimension >=3 branch we may choose the lexicographically least
# integral anchor: the dimension at it is still the dimension of the fiber.
# Split off Horn equalities. On a coefficient-one Horn equality the LR
# coefficient factors at every dilation into two coefficients of lower rank.
# At base 3 one factor is 3 and the other 1. Rank 5 covers smaller ranks
# by zero padding, and the base-one factor is constant by Fulton.
n = 6
P = [(x,y) for x in range(n+1) for y in range(n+1-x)]
I = [p for p in P if min(*p,n-sum(p))>0]
dirs = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def plus(a,b): return (a[0]+b[0],a[1]+b[1])
adj = {p:{plus(p,d) for d in dirs}.intersection(P) for p in P}
edges,rows = [],[]
for p in P:
    for q in sorted(adj[p]):
        opp = adj[p]&adj[q]
        if p<q and len(opp)==2:
            edges.append((p,q))
            rows.append([int(a==p or a==q)-int(a in opp) for a in P])
H=np.array(rows,dtype=np.int64)
D=H[:,[P.index(p) for p in I]]
m,k=D.shape
stars=[]
for p in I:
    e=[edges.index(tuple(sorted((p,plus(p,d))))) for d in dirs]
    stars.append([(e[0],e[3]),(e[4],e[1]),(e[2],e[5])])
    a,b,c=stars[-1]
    assert np.array_equal(H[a[0]]-H[a[1]],H[b[0]]-H[b[1]])
    assert np.array_equal(H[a[0]]-H[a[1]],H[c[0]]-H[c[1]])
def ids(mask):
    while mask:
        a=mask&-mask
        yield a.bit_length()-1
        mask^=a
E=np.eye(len(P),dtype=int)
sides=[[(i,0) for i in range(n+1)],[(n-i,i) for i in range(n+1)],
       [(0,i) for i in range(n+1)]]
F=[np.diff(E[[P.index(p) for p in side]],axis=0) for side in sides]
def support(form):
    # Floating LP only proposes a vector; every used certificate is
    # verified as an exact nonnegative integer equality.
    res=linprog(np.ones(m),A_eq=H.T,b_eq=form,bounds=(0,None),method="highs")
    if res.success:
        for den in range(1,121):
            x=np.rint(den*res.x).astype(np.int64)
            if min(x)>=0 and np.array_equal(x@H,den*form):
                return sum(1<<int(i) for i in np.flatnonzero(x))
    return None

def schub(S):
    return tuple(a-j for j,a in reversed(list(enumerate(S))))
def lr1(l,u,v):
    if any(a>b for a,b in zip(l,v)) or sum(l)+sum(u)!=sum(v): return False
    cells=[(i,j) for i in range(len(v)) for j in reversed(range(l[i],v[i]))]
    used=[0]*len(u)
    tab={}
    def rec(t):
        if t==len(cells): return 1
        i,j=cells[t]
        count=0
        for a in range(tab.get((i-1,j),-1)+1,tab.get((i,j+1),len(u)-1)+1):
            if used[a]==u[a] or (a and used[a]==used[a-1]): continue
            tab[i,j]=a
            used[a]+=1
            count+=rec(t+1)
            used[a]-=1
            del tab[i,j]
            if count>=2: break
        return count
    return rec(0)==1

pool=IDPool()
sol=Solver(name="g4")
def clause(*c): sol.add_clause([int(a) for a in c])
cap=4
T=[[0]+[pool.id() for _ in range(cap)] for i in range(m)]
for r in T:
    for a,b in zip(r[1:],r[2:]): clause(-b,a)
for pairs in stars:
    t={s:pool.id() for s in range(1-cap,cap+1)}
    for s in range(2-cap,cap+1): clause(-t[s],t[s-1])
    for a,b in pairs:
        for u in range(cap+1):
            for j in range(cap):
                clause(*([-T[a][u]] if u else []),T[b][j+1],t[u-j])
                clause(*([-T[b][u]] if u else []),T[a][j+1],-t[j-u+1])

horn=Counter()
for r in range(1,n):
    S=list(it.combinations(range(n),r))
    for a,b,c in it.product(S,repeat=3):
        if not lr1(schub(a),schub(b),schub(c)): continue
        form=F[0][list(a)].sum(axis=0)+F[1][list(b)].sum(axis=0)-F[2][list(c)].sum(axis=0)
        s=support(form)
        if s is None: horn["skipped"]+=1; continue
        clause(*(T[i][1] for i in ids(s)))
        horn["exact strict Horn clauses"]+=1
print(dict(horn),flush=True)

# If a set of boundary gaps vanishes, propagate forced-zero rhombi and
# compute an exact lower bound on their rank over Q via reduction mod 2.
gaps=[support(X[i]-X[i+1]) for X in F for i in range(n-1)]
assert all(g is not None for g in gaps)
G=[pool.id() for g in gaps]
for g,lit in zip(gaps,G):
    for i in ids(g): clause(-T[i][1],lit)
    clause(-lit,*(T[i][1] for i in ids(g)))
def closure(z):
    while True:
        old=z
        for pairs in stars:
            if (any((z>>a)&1 for a,b in pairs) and
                any((z>>b)&1 for a,b in pairs)):
                for a,b in pairs:
                    pair=1<<a|1<<b
                    if z&pair: z|=pair
        if z==old: return z
d2=[sum((int(a)&1)<<j for j,a in enumerate(row)) for row in D]
def rank2(z):
    basis={}
    for i in ids(z):
        a=d2[i]
        while a:
            j=a.bit_length()
            if j not in basis:
                basis[j]=a
                break
            a^=basis[j]
    return len(basis)
bad=set()
ng=0
for size in range(len(G)+1):
    for js in it.combinations(range(len(G)),size):
        M=sum(1<<j for j in js)
        if any((M^(1<<j)) in bad for j in js):
            bad.add(M); continue
        z=0
        for j in js: z|=gaps[j]
        if rank2(closure(z))>=k-2:
            clause(*(G[j] for j in js))
            ng+=1
            bad.add(M)
print("minimal gap cuts, gap patterns excluding dimension >=3:",ng,len(bad),flush=True)

V=np.array(list(it.product((-1,0,1),repeat=k)),dtype=np.int8)
V=V[np.any(V,axis=1)]
Q=np.maximum(0,-(V@D.astype(np.int8).T))
assert Q.max()<=cap
neg=V[np.arange(len(V)),np.argmax(V!=0,axis=1)]<0
# Block the entire negative cube at the lex-minimal anchor. Only
# inclusion-minimal requirements need clauses.
minimal=[]
for idx in np.argsort(Q.sum(axis=1),kind="stable"):
    if not neg[idx]: continue
    s=sum(1<<(int(i)*cap+j) for i in np.flatnonzero(Q[idx]) for j in range(Q[idx,i]))
    if any((e&s)==e for e in minimal): continue
    minimal.append(s)
    clause(*(-T[i][int(Q[idx,i])] for i in np.flatnonzero(Q[idx])))
guards=[]
for idx in np.flatnonzero(~neg & (Q.max(axis=1)<=1)):
    g=pool.id()
    guards.append(g)
    clause(g,*(-T[i][1] for i in np.flatnonzero(Q[idx])))
for c in CardEnc.atmost(guards,2,vpool=pool).clauses: clause(*c)
print("negative cube blockers, cheap positive guards:",len(minimal),len(guards),flush=True)

# Try exact positive-dependence cuts at surviving tight sets. Any support
# of y>=0, yD=0 consists of equalities throughout the tangent cone.
# At rank >=k-2 its cone cannot pass the dimension test.
def dimcut(Z):
    A=D[Z]
    res=linprog(-np.ones(len(Z)),A_eq=A.T,b_eq=np.zeros(k),
                bounds=(0,1),method="highs")
    if not res.success: return None
    for den in range(1,301):
        y=np.rint(res.x*den).astype(np.int64)
        if min(y)<0 or np.any(y@A): continue
        J=Z[y>0]
        if rank2(sum(1<<int(i) for i in J))>=k-2: return J
        return None
    return None
stats=Counter()
start=time.monotonic()
for step in range(10000):
    sol.conf_budget(180000)
    ret=sol.solve_limited()
    if ret is False:
        print("EXACT UNSAT for strict Horn, rank 6, dimension >=3",dict(stats),flush=True)
        break
    if ret is None:
        print("SAT conflict budget, no exhaustion",dict(stats),flush=True)
        break
    model=set(sol.get_model())
    r=np.array([sum(a in model for a in row[1:]) for row in T],dtype=np.int8)
    feas=np.flatnonzero(np.all(Q<=r,axis=1))
    if len(feas)>=3:
        q=Q[feas[:3]].max(axis=0)
        clause(*(-T[i][int(q[i])] for i in np.flatnonzero(q)))
        stats["orthant"]+=1
    else:
        cut=dimcut(np.flatnonzero(r==0))
        if cut is not None:
            clause(*(T[i][1] for i in cut))
            stats["dimension"]+=1
        else:
            print("surviving relaxation, cap=4, clipped slacks",r.tolist(),
                  "cube moves",V[feas].tolist(),"cuts",dict(stats),flush=True)
            break
    if time.monotonic()-start>175:
        print("time budget, no exhaustion",dict(stats),flush=True); break
```
