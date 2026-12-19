```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import lcm
import numpy as np
from scipy.optimize import linprog

# Close or locate the low-count exceptions of Turn 10 at D=W=1,
# mu2>mu3. Here the last-three ballot test is automatic, so every
# admissible (missing one, delayed two) contributes a full rank-six LR
# coefficient. Test the actual Horn chamber, not just its cost support.

@lru_cache(None)
def lr(A,B,C,cap=None):
    if any(x>y for x,y in zip(A,C)) or sum(A)+sum(B)!=sum(C): return 0
    cells=[(i,j) for i in range(len(C)) for j in range(C[i]-1,A[i]-1,-1)]
    grid,used={},[0]*len(B)
    def rec(k):
        if k==len(cells): return 1
        i,j=cells[k]; z=0
        for t in range(grid.get((i-1,j),-1)+1,min(i,grid.get((i,j+1),len(B)-1))+1):
            if used[t]>=B[t] or (t and used[t]>=used[t-1]): continue
            grid[i,j]=t; used[t]+=1
            z+=rec(k+1)
            used[t]-=1; del grid[i,j]
            if cap and z>=cap: return cap
        return z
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
                if lr(P[I],P[J],P[K],2)==1: H.append((I,J,K))
    return H

H6,H8=horns(6),horns(8)
assert (len(H6),len(H8))==(521,8499)
set8=set(H8)
for I,J,K in H6:
    H=(0,)+tuple(i+1 for i in I),(1,)+tuple(j+2 for j in J),(1,)+tuple(k+2 for k in K)
    assert H in set8 and 2<=len(H[0])<=6
assert ((0,1),(1,2),(1,2)) in set8

# Coefficient vectors on the 21 gaps plus constant. Normalize the two
# input bottom entries to zero. Set nu1=mu1+1 to impose D=1 identically.
eye=np.eye(22,dtype=np.int32); one=eye[-1]
L=tuple(sum(eye[i:7],start=0*one) for i in range(8))
U=tuple(sum(eye[7+i:14],start=0*one) for i in range(8))
V=tuple(U[0]+one-sum(eye[14:14+i],start=0*one) for i in range(8))
def form(P,h):
    I,J,K=h
    return sum((P[0][i] for i in I),start=0*one)+sum(P[1][j] for j in J)-sum(P[2][k] for k in K)
P=L,U,V
trace=sum(L)+sum(U)-sum(V)
wall=L[0]+U[1]-V[1]-one
rows=[trace,-trace,wall,-wall,V[-1],
      L[0]-L[-1]-5*one,U[0]-U[-1]-5*one,V[0]-V[-1]-5*one]
rows.extend(form(P,h)-(1 if len(h[0]) in (1,7) else 2)*one for h in H8)
mat=np.array(rows,dtype=np.int32)
A=mat[:,:21].copy(); rhs=-mat[:,21].copy()
base=list(range(8))

def parts(g): return tuple(sum(g[i:]) for i in range(8))
def cost(p): return sum(t*(t-1)//2 for t in Counter(p).values())
pats=[(g,parts(g),cost(parts(g))) for g in product((0,1),repeat=7) if cost(parts(g))<=9]
def pairs(k,g,h):
    for r in range(6):
        if not k[r]: continue
        ones=[v-int(i==r) for i,v in enumerate(k)]
        for p in range(6):
            if g+h+sum(ones[:p])<1: continue
            if int(r==p)+(g if p==0 else ones[p-1])<1: continue
            yield r,p

pre=Counter(); survivors=[]
for lg,l,lc in pats:
    g=lg[0]; k=lg[1:]
    if not sum(k): continue
    for ug,u,uc in pats:
        if not ug[1] or lc+uc>13: continue
        for vg,v,vc in pats:
            if lc+uc+vc>13 or not vg[1]: continue
            h=vg[0]
            if not ug[0] and sum(k)+g+h>2: continue
            d=10-cost(l[1:-1])-cost(u[2:])-cost(v[2:])
            b=min(4,max(1,d+1))
            lb=b*int(g and h)+sum(b if p==r else 1 for r,p in pairs(k,g,h))
            pre[g,h,min(lb,4)]+=1
            if lb<4: survivors.append((lg+ug+vg,g,h,d,lb))
print("Initial distinct-class bounds on supports:",sorted(pre.items()),flush=True)
print("Low-bound supports submitted to exact feasibility:",len(survivors),flush=True)

# Floating point is only a certificate finder. Every rejected support
# must have a checked integer Farkas combination on y=positive_gap-1>=0.
# Every retained point must satisfy ALL constraints in exact arithmetic.
used_cuts=Counter()
proofs=Counter()
def chamber(mask):
    cols=np.flatnonzero(mask)
    M=A[:,cols].copy()
    b=rhs-M.sum(axis=1)
    direct=np.flatnonzero((M.max(axis=1)<=0)&(b>0))
    if len(direct):
        i=int(direct[0])
        assert (M[i]<=0).all() and b[i]>=1
        used_cuts[i]+=1; proofs[1]+=1
        return None
    ids=sorted(set(base)|set(i for i,_ in used_cuts.most_common(35)))
    for _ in range(100):
        m=M[ids]; v=b[ids]
        # Phase I: m*y+t >= v. If t>0, its inequality multipliers
        # can be combined to produce row coefficients <=0 and RHS >0.
        sol=linprog([0]*len(cols)+[1],A_ub=-np.column_stack((m,np.ones(len(ids)))),
                    b_ub=-v,bounds=(0,None),method="highs")
        assert sol.success
        if sol.x[-1]>1e-8:
            w=[Fraction(float(-x)).limit_denominator(100000) for x in sol.ineqlin.marginals]
            den=lcm(*(x.denominator for x in w))
            w=[int(x*den) for x in w]
            nz=[i for i,t in enumerate(w) if t]
            assert min(w)>=0 and all(sum(w[i]*int(m[i,j]) for i in nz)<=0 for j in range(len(cols)))
            assert sum(w[i]*int(v[i]) for i in nz)>0
            proofs[len(nz)]+=1
            for i in nz: used_cuts[ids[i]]+=1
            return None
        y=[Fraction(float(t)).limit_denominator(100000) for t in sol.x[:-1]]
        den=lcm(*(t.denominator for t in y))
        ynum=np.array([int(t*den) for t in y],dtype=np.int64)
        assert min(ynum)>=0
        margins=M@ynum-den*b
        if min(margins)>=0:
            pt=[Fraction(0)]*21
            for i,t in zip(cols,y): pt[i]=1+t
            return tuple(pt)
        order=np.argsort(margins)[:8]
        new={int(i) for i in order if margins[i]<0}
        assert new-set(ids)
        ids=sorted(set(ids)|new)
    raise RuntimeError("unresolved separation")

out=Counter(); examples={}; small=[]
for mask,g,h,d,lb in survivors:
    pt=chamber(mask)
    key=(g,h,d,lb)
    if pt is None: out[key,"infeasible"]+=1; continue
    integral=all(v.denominator==1 for v in pt)
    out[key,"integer" if integral else "rational"]+=1
    if not integral:
        examples.setdefault((g,h,"rational"),pt)
        continue
    x=np.array([int(t) for t in pt]+[1],dtype=np.int64)
    l,u,n=tuple(tuple(int(z@x) for z in side) for side in P)
    k=tuple(l[i-1]-l[i] for i in range(2,8))
    alpha,beta,gamma=l[1:-1],u[2:],n[2:]
    counts=[lr(alpha,beta,gamma) if g and h else 0]+[0]*6
    for r,p in pairs(k,l[0]-l[1],n[0]-n[1]):
        a=tuple(z+int(i==p)-int(i==r) for i,z in enumerate(alpha))
        assert all(i>=j for i,j in zip(a,a[1:]))
        counts[1+p]+=lr(a,beta,gamma)
    ex=(sum(counts),l,u,n,tuple(counts))
    ek=(g,h,"integer")
    if ek not in examples or ex<examples[ek]: examples[ek]=ex
    if sum(counts)<=3:
        assert lr(l,u,n)==sum(counts)
        small.append(ex)
print("Exact chamber results (g+,h+,rank6 bound,initial class lb):",sorted(out.items()))
print("Integer Farkas certificates by nonzero row count:",sorted(proofs.items()),
      "distinct rows used",len(used_cuts))
for key,ex in sorted(examples.items()): print("retained example",key,ex)
print("Exact total <=3:",small)
```
