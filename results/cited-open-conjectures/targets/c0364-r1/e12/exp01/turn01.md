```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="lr8_row2_"))
src = r'''
from itertools import combinations
from functools import lru_cache

@lru_cache(None)
def lr(A,B,C):
    if sum(A)+sum(B)!=sum(C) or any(x>y for x,y in zip(A,C)):
        return 0
    cells=[(i,j) for i in range(len(C)) for j in range(C[i]-1,A[i]-1,-1)]
    used=[0]*len(B)
    grid={}
    def rec(k):
        if k==len(cells): return 1
        i,j=cells[k]
        lo=grid.get((i-1,j),-1)+1
        hi=min(i,grid.get((i,j+1),len(B)-1))
        ans=0
        for t in range(lo,hi+1):
            if used[t]>=B[t] or (t and used[t]>=used[t-1]): continue
            grid[i,j]=t
            used[t]+=1
            ans+=rec(k+1)
            used[t]-=1
            del grid[i,j]
        return ans
    return rec(0)

@lru_cache(None)
def horn(n):
    ans=set()
    for r in range(1,n):
        S=list(combinations(range(n),r))
        P={I:tuple(reversed([x-i for i,x in enumerate(I)])) for I in S}
        bucket={}
        for I in S: bucket.setdefault(sum(P[I]),[]).append(I)
        for I in S:
            for J in S:
                for K in bucket.get(sum(P[I])+sum(P[J]),()):
                    if lr(P[I],P[J],P[K])==1: ans.add((I,J,K))
    return frozenset(ans)

def cost(p):
    return sum(i<j and x==y for i,x in enumerate(p) for j,y in enumerate(p))

def parts(g):
    return tuple(sum(g[i:]) for i in range(len(g)+1))
'''
(work/"core.py").write_text(src)
exec(src)
H6,H7,H8=map(horn,(6,7,8))
print("workspace:",work)
print("proper coefficient-one Horn counts:", list(map(len,(H6,H7,H8))))

# Zero-based indices. A formal affine form is its vector of 24 coefficients
# followed by its constant. This checks slack identities, not sampled values.
def unit(i):
    return tuple(int(i==j) for j in range(25))
def plus(*terms):
    return tuple(map(sum,zip(*terms)))
def neg(v):
    return tuple(-x for x in v)
L,U,V=[tuple(unit(i+t) for i in range(8)) for t in (0,8,16)]
one=unit(24)
W=plus(L[0],U[1],neg(V[1]))
gap=plus(V[0],neg(V[1]))
parent=(L,U,V)
child=(L[1:],U[:1]+U[2:],(plus(V[0],neg(one)),)+V[2:])
def slack(B,h):
    I,J,K=h
    return plus(*(B[0][i] for i in I),*(B[1][j] for j in J),
                *(neg(B[2][k]) for k in K))

bounds=Counter()
possible_ties=[]
for h in sorted(H7):
    I,J,K=h
    a,b=int(0 in J),int(0 in K)
    assert a>=b
    lift=lambda T: tuple(i+int(i!=0) for i in T)
    I8=(0,)+tuple(i+1 for i in I)
    J8=tuple(sorted((1,)+lift(J)))
    K8=tuple(sorted((0 if a>b else 1,)+lift(K)))
    h8=(I8,J8,K8)
    assert h8 in H8
    adjust=plus(W,neg(one) if b else (0,)*25,neg(gap) if a>b else (0,)*25)
    assert slack(parent,h8)==plus(slack(child,h),adjust)
    # W=1, nu1-nu2>=1. Parent rank 2..6 slacks >=2, rank 7 >=1.
    lb=(2 if len(I8)<=6 else 1)-1+b+(a>b)
    bounds[len(I),lb]+=1
    if lb==0: possible_ties.append((h,h8))
print("reduced rank, certified slack lower bound -> multiplicity:",sorted(bounds.items()))
print("all possible reduced tight facets (child,parent), zero based:",possible_ties)
assert len(possible_ties)==1
h,h8=possible_ties[0]
assert plus(slack(child,h),one)==plus(V[0],neg(L[7]),neg(U[0]))
assert slack(parent,h8)==plus(V[0],neg(L[7]),neg(U[0]))

# On that tie, the further rank-six triple drops L7,U1,V1 from
# the child. No other rank-six Horn equality is hidden by the projection.
for I,J,K in H6:
    assert (I,tuple(j+1 for j in J),tuple(k+1 for k in K)) in H7

# Dualizing lambda and exchanging mu and nu sends this exceptional tie to
# delta_1=1 with nu (a positive-leading-gap partition) as an input.
def comp(T): return tuple(i for i in range(8) if i not in T)
for I,J,K in H8:
    assert (comp(tuple(7-i for i in I)),comp(K),comp(J)) in H8
print("checked all rank-six lifts and rank-eight dual Horn permutations")

# Width-independent dimension stratification on the Horn-strict child.
# Only the distinction nu1-nu2 = 1 vs >=2 can change its plateau cost.
patterns=[parts(g) for g in product((0,1),repeat=7)]
Cp={p:cost(p) for p in patterns}
def by_signature(items):
    return Counter(items)
ls=by_signature((Cp[p],cost(p[1:])) for p in patterns if p[0]>p[1] and Cp[p]<=9)
us=by_signature((Cp[p],cost(p[:1]+p[2:]),p[1]>p[2]) for p in patterns if Cp[p]<=9)
vs=Counter()
for p in patterns:
    if Cp[p]>9 or p[0]==p[1]: continue
    for extra in (0,1):
        vs[Cp[p],cost((p[0]+extra-1,)+p[2:])]+=1
dims=Counter()
for ((x,X),nx),((y,Y,mu_gap),ny),((z,Z),nz) in product(ls.items(),us.items(),vs.items()):
    if x+y+z>13: continue
    d=15-X-Y-Z
    dims[d]+=nx*ny*nz
    assert d>=2 and (d>2 or mu_gap)
print("support-cell counts by strict-child dimension, before feasibility:",sorted(dims.items()))
print("Every dimension-two survivor has mu2>mu3.")
```
