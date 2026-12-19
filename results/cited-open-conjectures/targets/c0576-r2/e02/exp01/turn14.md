```python
from itertools import combinations, permutations, product
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

# Test the remaining empty-flag obstruction on a nonrepresentable matroid:
# two disjoint central lines visible from the same exterior line. No h cutoff.
E=frozenset(range(8))
P=list(map(frozenset,combinations(sorted(E),2)))
legs=[frozenset((2*i,2*i+1)) for i in range(4)]
quads=[legs[i]|legs[j] for i,j in combinations(range(4),2) if (i,j)!=(2,3)]
H=quads+[frozenset(t) for t in combinations(sorted(E),3) if not any(set(t)<=A for A in quads)]
pen=[[j for j,A in enumerate(H) if L<=A] for L in P]
G=[]
for pi in permutations(range(4)):
    if set(pi[2:])!={2,3}: continue
    for flips in product(range(2),repeat=4):
        G.append([2*pi[v//2]+((v%2)^flips[v//2]) for v in range(8)])

def run(T):
    I=[i for i,L in enumerate(P) if L<=T]
    O=[i for i,L in enumerate(P) if not L<=T]
    vis={v:{i:j for j in pen[v] for i in I if P[i]<=H[j]} for v in O}
    missing=sorted({tuple(sorted(vis[v])) for v in O if not P[v]&T and len(vis[v])==2})
    maps=[[P.index(frozenset(g[v] for v in L)) for L in P] for g in G if {g[v] for v in T}==T]
    supports=[]
    def visit(s,rest,common):
        if all(tuple(s)<=tuple(sorted(g[v] for v in s)) for g in maps): supports.append(s)
        for t,v in enumerate(rest):
            w=common if P[v]&T else common&P[v]
            if w and all(not (P[v]&P[u]&T) and len(vis[v].keys()&vis[u].keys())==1
                         and all(vis[v][i]==vis[u][i] for i in vis[v].keys()&vis[u].keys()) for u in s):
                visit(s+[v],rest[t+1:],w)
    visit([],O,E-T)
    print("T",sorted(T),"support orbits",dict(sorted(Counter(map(len,supports)).items())),
          "problematic virtual loads",[[sorted(P[i]) for i in U] for U in missing],flush=True)

    # All heights remain independent. Impose flag inequalities in the full
    # matroid, not on just the union of the two problematic central lines.
    off=len(P); di=off+len(H); delta={i:di+t for t,i in enumerate(I)}
    w=di+len(I); wp=w+8; n=wp+56
    e=np.eye(n,dtype=np.int64); h=e[off+H.index(T)]
    base=[]
    def put(v,b=0): base.append((v,b))
    def eq(v,b): put(v,b);put(-v,-b)
    put(-h,-1)
    for j,A in enumerate(H):
        X=e[off+j]; put(X-h)
        if len(A&T)<2: put(X,2)
        edges=[i for i,K in enumerate(P) if K<=A]
        for p in A: put(sum(e[i] for i in edges if p in P[i])-X)
        for i,k in combinations(edges,2):
            if not P[i]&P[k]: put(e[i]+e[k]-X)
    for i,js in enumerate(pen):
        put(sum(e[off+j] for j in js)-(len(js)-1)*e[i]-h,2)
    for i in I:
        js=[j for j in pen[i] if H[j]!=T]
        put(e[delta[i]],1)
        put(2*e[delta[i]]+len(js)*e[i]-sum(e[off+j] for j in js))
    eq(sum(e[w+p] for p in E)-h,2)
    for j,A in enumerate(P+H): put(e[j]-sum(e[w+p] for p in A))
    for p in E:
        u={v:e[wp+7*p+j] for j,v in enumerate(sorted(E-{p}))}
        eq(sum(u.values())-h,2)
        for j,A in enumerate(P+H):
            if p in A: put(e[j]-sum(u[v] for v in A-{p}))

    stats=Counter(); fails=[]
    def solve(rows):
        A=np.array([v for v,b in rows]); B=np.array([b for v,b in rows])
        mat=csr_matrix(np.column_stack((A,-np.ones(len(B),dtype=np.int64))))
        sol=linprog([0]*n+[1],A_ub=mat,b_ub=B,bounds=(0,None),method='highs')
        assert sol.success
        def exact(vals):
            f=[Fraction(float(x)).limit_denominator(10000) for x in vals]
            d=lcm(*(x.denominator for x in f))
            return d,np.array([int(y*d) for y in f],dtype=np.int64)
        if sol.x[-1]>1e-8:
            d,y=exact(-sol.ineqlin.marginals)
            assert min(y)>=0 and min(y@A)>=0 and int(y@B)<0
            stats["exact Farkas leaves"]+=1
            return None
        d,x=exact(sol.x[:-1])
        assert min(x)>=0 and max(A@x-d*B)<=0
        return d,x
    for S in supports:
        stab=[g for g in maps if {g[v] for v in S}==set(S)]
        forced={i:j for v in S for i,j in vis[v].items()}
        mult={i:sum(i in vis[v] for v in S) for i in I}
        rows=base.copy()
        for v in O:
            rows.append((e[v],2 if v in S else 1))
            if v in S: rows.append((-e[v],-2))
        for i,j in forced.items():
            rows.extend([(-e[delta[i]],-1),(e[i]-e[off+j],-2)])
        for U in missing:
            if any(tuple(sorted(g[i] for i in U))<U for g in stab): continue
            stats["support/load orbits"]+=1
            # Integer failure: h+1-|S| - sum_U(c_i+delta_i-m_i) <= -1.
            bad=(h-sum(e[i]+e[delta[i]] for i in U),len(S)-2-sum(mult[i] for i in U))
            def branch(extra,fixed):
                res=solve(rows+[bad]+extra)
                if res is None: return
                den,x=res
                for i in U:
                    if i in forced or i in fixed or not x[delta[i]]: continue
                    js=[j for j in pen[i] if H[j]!=T]
                    if any(x[off+j]-x[i]==2*den for j in js): continue
                    stats["mark branches"]+=1
                    branch(extra+[(e[delta[i]],0)],fixed|{i})
                    for j in js: branch(extra+[(e[i]-e[off+j],-2)],fixed|{i})
                    return
                stats["unexcluded leaves"]+=1
                if len(fails)<3:
                    fails.append((S,U,den,int(x@h),[(sorted(P[v]),int(x[v])) for v in range(off) if x[v]],
                                  [(sorted(A),int(x[off+j])) for j,A in enumerate(H) if x[off+j]]))
            branch([],set())
    print("all-height virtual-point charge tests",dict(stats),"first relaxation failures",fails,flush=True)

run(legs[0]|legs[1])
run(legs[0]|legs[2])
```
