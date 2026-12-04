```python
from itertools import product
from collections import defaultdict
from functools import lru_cache
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Coordinates ordered as C_q, C_q, C_(q/2), C_(q/2).
U = [(0,0),(0,1),(1,0),(1,1)]
V = [(0,0),(1,0),(0,1)]
G = [(a,b,c+a*b,d) for a,b in U for c,d in V]
def valid(X,q):
    return sum(X)==3*q and all(sum(x*g[j] for x,g in zip(X,G))%m==0
                                for j,m in enumerate((q,q,q//2,q//2)))

def small_witnesses(q):
    # Meet in the middle: enumerate every target multiplicity vector with X_i<q.
    mods = (q,q,q//2,q//2)
    def key(X,half):
        return (sum(X),*(sum(x*g[j] for x,g in zip(X,half))%m
                          for j,m in enumerate(mods)))
    halves = defaultdict(list)
    for X in product(range(q),repeat=6):
        halves[key(X,G[:6])].append(X)
    result = []
    for Y in product(range(q),repeat=6):
        l,*s = key(Y,G[6:])
        for X in halves.get((3*q-l,*((-a)%m for a,m in zip(s,mods))),()):
            result.append(X+Y)
    assert all(valid(X,q) for X in result)
    return result

seed = small_witnesses(4)
print("q=4 exact number of distinct target multiplicity vectors:",len(seed),flush=True)

actions = []
for swap,f1,f2 in product(range(2),repeat=3):
    p = []
    for a,b in U:
        if swap: a,b = b,a
        for j in range(3):
            jp = 1-j if f1^f2 and j<2 else j
            p.append(3*U.index((a^f1,b^f2))+jp)
    actions.append(tuple(p))
Isets = [tuple(i for i in range(4) if mask>>i&1) for mask in range(1,15)]

def flow(M,R,C):
    n = 9
    A = [[0]*n for _ in range(n)]
    for i in range(4):
        A[7][i] = R[i]
        A[i][4:7] = M[3*i:3*i+3]
    for j in range(3):
        A[4+j][8] = C[j]
    total = 0
    while total<sum(R):
        par = [-1]*n
        par[7] = 7
        queue = [7]
        for i in queue:
            for j,w in enumerate(A[i]):
                if w and par[j]<0:
                    par[j]=i
                    queue.append(j)
            if par[8]>=0: break
        assert par[8]>=0
        j,delta=8,sum(R)-total
        while j!=7:
            i=par[j]; delta=min(delta,A[i][j]); j=i
        j=8
        while j!=7:
            i=par[j]; A[i][j]-=delta; A[j][i]+=delta; j=i
        total+=delta
    return tuple(A[4+j][i] for i in range(4) for j in range(3))

def target(M,q):
    T,s=3*q,q//2
    rc=tuple(sum(M[3*i:3*i+3]) for i in range(4))
    cc=tuple(sum(M[j::3]) for j in range(3))
    MI=[tuple(sum(M[3*i+j] for i in I) for j in range(3)) for I in Isets]
    @lru_cache(None)
    def bound(C):
        return tuple(sum(map(min,C,m)) for m in MI)
    for a,b in product((q,2*q,0,3*q),repeat=2):
        lo=max(0,a+b-T,a-rc[2],b-rc[1])
        hi=min(a,b,rc[3],rc[0]+a+b-T)
        for z in range(lo,hi+1):
            R=(T-a-b+z,b-z,a-z,z)
            demand=tuple(sum(R[i] for i in I) for I in Isets)
            for c2 in range(0,min(T,cc[2])+1,s):
                for c1 in range((-z)%s,min(cc[1],T-c2)+1,s):
                    C=(T-c2-c1,c1,c2)
                    if C[0]<=cc[0] and all(x<=y for x,y in zip(demand,bound(C))):
                        X=flow(M,R,C)
                        assert valid(X,q) and all(0<=x<=m for x,m in zip(X,M))
                        return X
    return None

def experiment(q,seconds):
    start=monotonic()
    cap,L=q-1,6*q-4
    lit=lambda i,x: i*cap+x
    nv=12*cap
    cnf=CardEnc.atleast(list(range(1,nv+1)),bound=L,top_id=nv,
                        encoding=EncType.cardnetwrk)
    for i in range(12):
        for t in range(2,q):
            cnf.append([-lit(i,t),lit(i,t-1)])
    seen=set()
    def clause(X):
        return tuple(-lit(i,x) for i,x in enumerate(X) if x)
    for X in seed:
        c=clause(tuple(x*(q//4) for x in X))
        cnf.append(c)
        seen.add(c)
    n=0
    with Solver(name='g4',bootstrap_with=cnf.clauses) as so:
        while monotonic()-start<seconds:
            so.conf_budget(3000)
            sat=so.solve_limited()
            if sat is False:
                print("dyadic q",q,"EXHAUSTED; seed clauses",len(seed),
                      "additional models",n,"total witness clauses",len(seen),flush=True)
                return
            if sat is None: continue
            model=set(so.get_model())
            M=[sum(lit(i,t) in model for t in range(1,q)) for i in range(12)]
            ex=sum(M)-L
            for i in sorted(range(12),key=lambda i:(M[i],i)):
                d=min(M[i],ex); M[i]-=d; ex-=d
            assert ex==0 and sum(M)==L
            X=target(M,q)
            if X is None:
                print("dyadic CANDIDATE",q,M,"all margin/cut cases failed",flush=True)
                return
            n+=1
            added=0
            for g in actions:
                Y=tuple(X[j] for j in g)
                assert valid(Y,q)
                c=clause(Y)
                if c not in seen:
                    so.add_clause(c); seen.add(c); added+=1
            assert added
            if n==1: print("dyadic q",q,"first residual model and witness",M,X,flush=True)
    print("dyadic q",q,"INCOMPLETE;",n,"models,",len(seen),"witness clauses",flush=True)

for q,seconds in ((4,25),(8,115),(16,115)):
    experiment(q,seconds)
```
