```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product

# Flat leading pairs, mu2>mu3. A reserved-row child C_s can be tight
# only on complementary Weyl facets missing the SAME first-input index.
# Factor one such equality. Test which of the 521 facets of the rank-six
# factor could actually still be tight, using exact dominance lifts.
@lru_cache(None)
def lr(A,B,C):
    if any(x>y for x,y in zip(A,C)) or sum(A)+sum(B)!=sum(C): return 0
    cells=[(i,j) for i in range(len(C)) for j in range(C[i]-1,A[i]-1,-1)]
    grid,used={},[0]*len(B)
    def rec(k):
        if k==len(cells): return 1
        i,j=cells[k]; ans=0
        for t in range(grid.get((i-1,j),-1)+1,min(i,grid.get((i,j+1),len(B)-1))+1):
            if used[t]>=B[t] or (t and used[t]>=used[t-1]): continue
            grid[i,j]=t; used[t]+=1
            ans+=rec(k+1)
            used[t]-=1; del grid[i,j]
            if ans>=2: return 2
        return ans
    return rec(0)

def horns(n):
    H=[]
    for r in range(1,n):
        S=list(combinations(range(n),r))
        P={I:tuple(x-i for i,x in reversed(list(enumerate(I)))) for I in S}
        bucket=defaultdict(list)
        for K in S: bucket[sum(P[K])].append(K)
        for I,J in product(S,repeat=2):
            for K in bucket[sum(P[I])+sum(P[J])]:
                if lr(P[I],P[J],P[K])==1: H.append((I,J,K))
    return H

H6,H7,H8=map(horns,(6,7,8))
assert list(map(len,(H6,H7,H8)))==[521,2042,8499]
H8=set(H8)
def miss(n,S): return next(i for i in range(n) if i not in S)
def embed(S,i): return tuple(j+int(j>=i) for j in S)
def lift(H):
    I,J,K=H
    f=lambda i:i+int(i!=0)
    return ((0,)+tuple(i+1 for i in I),
            tuple(sorted((1,)+tuple(map(f,J)))),
            tuple(sorted((0 if (0 in J and 0 not in K) else 1,)+tuple(map(f,K)))))
assert all(lift(H) in H8 for H in H7)

# For ordered spectra, if a known Horn slack is <= a target slack then
# the former is a lower bound. Keep masks of all qualifying inequalities.
@lru_cache(None)
def candidates(side,T):
    def ok(S):
        return all(x<=y for x,y in zip(S,T)) if side==2 else all(x>=y for x,y in zip(S,T))
    return sum(1<<j for j,H in enumerate(H7) if len(H[0])==len(T) and ok(H[side]))
def lifts_of(T):
    return candidates(0,T[0]) & candidates(1,T[1]) & candidates(2,T[2])

unresolved={}; levels=Counter()
factors={}
for z,H in enumerate(H7):
    if len(H[0])!=6: continue
    E=tuple(miss(7,S) for S in H)
    i,j,k=E
    if not i: continue  # only a lower row can be reserved
    assert i+j-k==6
    par=tuple(miss(8,S) for S in lift(H))
    assert par[0]==i+1
    # Remove i,j,k from A,B,C. On the trace hyperplane the tie says
    # C[k]=A[i]+B[j]. Inserting ALL three missing indices into a test
    # slack, or inserting none, thus gives the same rank-six slack.
    strict=sum(1<<a for a,F in enumerate(H7) if len(F[0])<6 or i in F[0])
    strict_any=0; potential=[]
    for F in H6:
        no=tuple(embed(S,t) for S,t in zip(F,E))
        yes=tuple(tuple(sorted(S+(t,))) for S,t in zip(no,E))
        w=lifts_of(no)|lifts_of(yes)
        if w&strict: strict_any+=1
        else: potential.append((F,w))
    unresolved[E]=potential
    factors.setdefault(i,[]).append(E)
    levels[i,len(potential),sum(not w for _,w in potential)]+=1
print("Rank-six tests after factoring C_s; (reserved child index,possible ties,no direct lift):",
      sorted(levels.items()),flush=True)
for E,P in sorted(unresolved.items()):
    print("omitted (i,j,k)",E,"possibly tight by rank",
          dict(sorted(Counter(len(F[0]) for F,_ in P).items())),
          "first unresolved",P[0][0] if P else None)

# Sharpen the test using dominance on the ORIGINAL partitions. In the
# rank-six factor the reserved box has disappeared: all coordinates are
# original entries. Input/output tails have an equal number of selected
# indices (r). We may pad the three sums by selected omitted indices
# so long as cardinalities agree. The trace, W=1, g=h=0 and the chosen
# complementary unit tie give exact CONSTANTS for many such paddings.
# More generally, the difference can be bounded by nonnegative gaps:
# eliminate four identities and use the exact gaps of the chosen support.
import numpy as np
from fractions import Fraction
from math import lcm
from scipy.optimize import linprog

# Common continuous chamber for each reserved index and its unit tie.
# Variable coordinates are the 24 original ordered parts. Do not assume
# any further gap pattern: this stage tests implications for all widths.
eye=np.eye(24,dtype=np.int64)
L,U,N=[eye[t:t+8] for t in (0,8,16)]
def row(B,H):
    I,J,K=H
    return B[0][list(I)].sum(axis=0)+B[1][list(J)].sum(axis=0)-B[2][list(K)].sum(axis=0)
B=(L,U,N)
base=[(row(B,H),1 if len(H[0]) in (1,7) else 2) for H in sorted(H8)]
base.extend((p[t]-p[t+1],0) for p in B for t in range(7))
def eq(rows,v,r):
    rows.extend(((v,r),(-v,-r)))
eq(base,L.sum(axis=0)+U.sum(axis=0)-N.sum(axis=0),0)
eq(base,L[0]+U[1]-N[1],1)
eq(base,L[0]-L[1],0); eq(base,N[0]-N[1],0)
base.append((U[1]-U[2],1))
# d>=3; d=2 has the old delta1 tie and is deliberately separate.
base.append((U[0]-U[1],1))
A=np.stack([a for a,b in base]); b=np.array([b for a,b in base],dtype=np.int64)
nf=len(H8)
proof=Counter(); outcomes=Counter(); examples={}; solved={}
from time import monotonic
start=monotonic()
for E,pending in sorted(unresolved.items(),key=lambda z:len(z[1])):
    i,j,k=E
    ah=[*range(1,8)]; uh=[0,2,3,4,5,6,7]; nh=[*range(1,8)]
    # At h=0, N[1] and N[0] agree. Child first input has a reserved
    # +1 at i, so rank-six trace is the unit complementary tie below.
    v=N[nh[k]]-L[ah[i]]-U[uh[j]]
    side=tuple(np.delete(x[idx],p,axis=0) for x,idx,p in zip(B,(ah,uh,nh),E))
    extra=[(v,1),(-v,-1),(L[ah[i]-1]-L[ah[i]],1)]
    # For every test, first see if the parent chamber + rank-six equality
    # is rationally infeasible. All LP variables are FREE; check an
    # exact zero combination in the Farkas certificate, not a sign test.
    common=set(range(nf,len(A))); retained=[]
    def check(f):
        AA=np.vstack((A,*[x for x,y in extra],f,-f))
        bb=np.r_[b,[y for x,y in extra],0,0]
        ids=set(common)|set(range(len(A),len(AA)))
        while True:
            use=sorted(ids); m=AA[use]; t=bb[use]
            sol=linprog([0]*24+[1],A_ub=-np.column_stack((m,np.ones(len(m)))),
                        b_ub=-t,bounds=[(None,None)]*24+[(0,None)],method="highs")
            assert sol.success
            if sol.x[-1]>1e-8:
                w=[Fraction(float(-x)).limit_denominator(10000) for x in sol.ineqlin.marginals]
                den=lcm(*(x.denominator for x in w))
                w=np.array([int(x*den) for x in w],dtype=np.int64)
                assert min(w)>=0 and not np.any(w@m) and w@t>0
                proof[np.count_nonzero(w)]+=1
                common.update(use[a] for a in np.flatnonzero(w) if use[a]<nf)
                return None
            y=[Fraction(float(x)).limit_denominator(10000) for x in sol.x[:-1]]
            den=lcm(*(x.denominator for x in y))
            num=np.array([int(x*den) for x in y],dtype=np.int64)
            margin=AA@num-bb*den
            if min(margin)>=0: return tuple(num),den
            new={int(a) for a in np.argsort(margin)[:8] if margin[a]<0}
            assert new-ids
            ids|=new
    for F,w in pending:
        if monotonic()-start>175: break
        pt=check(row(side,F))
        if pt is not None:
            retained.append(F)
            outcomes["not excluded",len(F[0])]+=1
            examples.setdefault((i,len(F[0])),(E,F,pt))
        else: outcomes["proved strict",len(F[0])]+=1
    if monotonic()-start>175: break
    solved[E]=tuple(retained)
print("Complete factored strata:",len(solved),"/",len(unresolved))
print("Additional exact rank-six facet decisions:",sorted(outcomes.items()))
print("Integer Farkas certificates by size:",sorted(proof.items()))
print("Universally Horn-strict rank-six factors:",[E for E,r in sorted(solved.items()) if not r])
print("Possible inherited equalities:",[(E,len(r)) for E,r in sorted(solved.items()) if r])
print("First surviving rational wall sample:",next(iter(examples.values()),None))
```
