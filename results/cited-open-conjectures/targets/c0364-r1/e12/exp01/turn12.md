```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog

# W=D=1, q=mu2-mu3>0. Only h=0, lambda7=lambda8 needs new work:
# otherwise the complementary D tie has a positive leading input gap.
# Split small lambda gaps exactly. If a shifted child would have to
# lose dimension, identify individual candidate tight facets in rank six.
@lru_cache(None)
def lr(A,B,C,cap=2):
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
            if cap and ans>=cap: return cap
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

H6,H8=horns(6),horns(8)
def pt(g): return tuple(sum(g[i:]) for i in range(len(g)+1))
def cost(p): return sum(t*(t-1)//2 for t in Counter(p).values())
def pairs(k,g):
    for r in range(6):
        if not k[r]: continue
        ones=[v-int(i==r) for i,v in enumerate(k)]
        for p in range(6):
            if g+sum(ones[:p]) and int(r==p)+(g if not p else ones[p-1]):
                yield r,p
def bound(d): return min(4,max(1,d+1))

# Distinguish lambda gap=2 from >=3 as well: after a one-box transfer,
# gap 2 can vanish, whereas gap >=3 cannot. Mu and nu need only supports.
pats=[(g,pt(g),cost(pt(g))) for g in product((0,1),repeat=7) if cost(pt(g))<=9]
U=[t for t in pats if t[0][1]]
V=[t for t in pats if not t[0][0] and t[0][1]]
surv=[]; summary=Counter(); obs=Counter()
for lg0,l0,lc in pats:
    if lg0[-1]: continue
    for ug,u,uc in U:
        if lc+uc>13: continue
        for vg,v,vc in V:
            if lc+uc+vc>13: continue
            d=10-cost(l0[1:-1])-cost(u[2:])-cost(v[2:])
            for_split=sum(bound(d) if p==r else 1 for r,p in pairs(lg0[1:],lg0[0]))
            if for_split>=4: continue
            for lg in product(*[(1,2,3) if t else (0,) for t in lg0]):
                if sum(lg)<5 and 3 not in lg: continue
                if sum(lg[1:])<2: continue # delta2=sum(k)
                # D=W=1, h=0: mu1-mu2=lambda1-lambda8-2 >=3.
                if not ug[0]: continue
                l=pt(lg); a=l[1:-1]; k=lg[1:]
                cases=list(pairs(k,lg[0]))
                lb=sum(bound(d) if r==p else 1 for r,p in cases)
                summary[bool(lg[0]),min(4,lb)]+=1
                if lb>=4: continue
                shifts=[]
                for r,p in cases:
                    ap=tuple(x+int(i==p)-int(i==r) for i,x in enumerate(a))
                    assert all(x>=y for x,y in zip(ap,ap[1:]))
                    ds=10-cost(ap)-cost(u[2:])-cost(v[2:])
                    if r!=p and lb-1+bound(ds)>=4: shifts.append((r,p,ds))
                obs[bool(lg[0]),d,lb,len(shifts)]+=1
                surv.append((lg,ug,vg,d,lb,tuple(cases),tuple(shifts)))
print("Refined counts on initially low supports:",sorted(summary.items()),flush=True)
print("Low cells: (g+,d,lb,#individual shifts requiring tightness):",sorted(obs.items()),flush=True)

# The continuous feasibility oracle works only in the nonzero, variable
# gaps of the chosen support. Validate each infeasibility implication
# and each feasible rational point exactly. Cache verified parent cuts.
eye=np.eye(22,dtype=np.int64); one=eye[-1]; zero=0*one
L=tuple(sum(eye[i:7],start=zero) for i in range(8))
M=tuple(sum(eye[7+i:14],start=zero) for i in range(8))
N=tuple(M[0]+one-sum(eye[14:14+i],start=zero) for i in range(8))
def form(B,h):
    return sum((B[0][i] for i in h[0]),start=zero)+sum(B[1][j] for j in h[1])-sum(B[2][k] for k in h[2])
P=L,M,N
trace=sum(L)+sum(M)-sum(N); W=L[0]+M[1]-N[1]-one
F=[trace,-trace,W,-W,N[-1],L[0]-5*one,M[0]-5*one,N[0]-N[-1]-5*one]
F.extend(form(P,h)-(1 if len(h[0]) in (1,7) else 2)*one for h in H8)
F=np.stack(F)
S=np.stack([form((L[1:-1],M[2:],N[2:]),h)-one for h in H6])
# A shifted child can be tight only on S_j=0 (unshifted slack=1).
common=Counter(); proof=Counter()
def oracle(A,b,rows):
    ids=set(range(8))|set(i for i,_ in common.most_common(24))|set(rows)
    while True:
        use=sorted(ids); m=A[use]; v=b[use]
        quick=np.flatnonzero((m.max(axis=1)<=0)&(v>0))
        if len(quick):
            i=int(quick[0]); assert max(m[i])<=0<v[i]
            proof[1]+=1
            return None
        sol=linprog([0]*A.shape[1]+[1],A_ub=-np.column_stack((m,np.ones(len(m)))),
                    b_ub=-v,bounds=(0,None),method="highs")
        assert sol.success
        if sol.x[-1]>1e-8:
            w=[Fraction(float(-x)).limit_denominator(100000) for x in sol.ineqlin.marginals]
            den=lcm(*(x.denominator for x in w))
            w=np.array([int(x*den) for x in w],dtype=np.int64)
            assert min(w)>=0 and max(w@m)<=0 and w@v>0
            proof[np.count_nonzero(w)]+=1
            for j in np.flatnonzero(w):
                if use[j]<len(F): common[use[j]]+=1
            return None
        y=[Fraction(float(x)).limit_denominator(100000) for x in sol.x[:-1]]
        den=lcm(*(x.denominator for x in y))
        y=np.array([int(x*den) for x in y],dtype=np.int64)
        assert min(y)>=0
        # The final appended -S rows apply only when selected.
        loss=A[:len(F)]@y-den*b[:len(F)]
        if min(loss)>=0:
            assert min(m@y-den*v)>=0
            return y,den
        nxt={int(i) for i in np.argsort(loss)[:6] if loss[i]<0}
        assert nxt-ids
        ids|=nxt

# Opposite slack rows only apply when explicitly selected by the recursion.
# Most impossible ties have a cheap obstruction: on the support, another
# unshifted strict child inequality is stronger by at least 1. Compare
# componentwise on the variable nonnegative gaps, including the offset.
from time import monotonic
start=monotonic(); result=Counter(); examples={}; tested=0
for lg,ug,vg,d,lb,cases,shifts in surv:
    z=np.array(lg+ug+vg+(1,),dtype=np.int64)
    cols=[i for i in range(7) if lg[i]==3]+[7+i for i,t in enumerate(ug) if t]+[14+i for i,t in enumerate(vg) if t]
    AA=np.vstack((F[:,cols],-S[:,cols])); bb=np.r_[-F@z,S@z]
    if oracle(AA,bb,()) is None:
        result["parent empty"]+=1; continue
    # Vectorized, exact dominance by any parent row or unshifted slack.
    HA=np.vstack((F[:,cols],S[:,cols]))
    HB=np.r_[F@z,S@z]
    @lru_cache(None)
    def impossible(j):
        return bool(np.any((HB<S[j]@z)&np.all(HA<=S[j,cols],axis=1)))
    choices=[]
    for r,p,ds in shifts:
        possible=[j for j,(I,J,K) in enumerate(H6) if r in I and p not in I and not impossible(j)]
        choices.append(possible)
    choices.sort(key=len)
    def find(i,chosen):
        if i==len(choices): return oracle(AA,bb,chosen)
        cs=choices[i]
        if any(len(F)+j in chosen for j in cs): return find(i+1,chosen)
        for j in cs:
            new=chosen+(len(F)+j,)
            if i+1<len(choices) and oracle(AA,bb,new) is None: continue
            t=find(i+1,new)
            if t is not None: return t
        return None
    sol=find(0,())
    if sol is None: result["strict-child improvement"]+=1
    else:
        y,den=sol; zz=den*z.copy(); zz[cols]+=y
        key=("remaining",bool(lg[0]),d,lb,tuple(map(len,choices)))
        result[key]+=1
        if key not in examples:
            example=(lg,ug,vg,den,tuple(zz[:-1]))
            if all(x%den==0 for x in zz):
                az=zz//den
                l,u,n=tuple(tuple(int(t@az) for t in side) for side in P)
                counts=[0]*7
                for r,p in cases:
                    a=tuple(t+int(i==p)-int(i==r) for i,t in enumerate(l[1:-1]))
                    counts[p+1]+=lr(a,u[2:],n[2:],None)
                example=(l,u,n,tuple(counts))
            examples[key]=example
    tested+=1
    if monotonic()-start>215: break
print("Results (only enumerated prefix if incomplete):",result,"cells:",sum(result.values()),"/",len(surv))
print("Verified Farkas certificates by size:",sorted(proof.items()))
print("First remaining examples:",list(examples.items())[:6])
```
