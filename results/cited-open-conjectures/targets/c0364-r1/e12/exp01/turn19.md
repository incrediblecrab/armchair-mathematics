```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from fractions import Fraction
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Last 268 rationally feasible scenarios of Turn 18: the three guaranteed
# marked tableaux must ALL have rigid rank-six continuations. Test this
# necessary condition simultaneously. A coefficient-two seed R obstructs
# rigidity whenever G-epsilon*R is Horn-feasible for small epsilon>0.
# Thus every usable seed gives a disjunction of actual Horn equalities.
start=monotonic()
@lru_cache(None)
def lr(A,B,C,cap=2):
    if min(A+B+C)<0 or any(a>c for a,c in zip(A,C)) or sum(A)+sum(B)!=sum(C): return 0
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
        b=defaultdict(list)
        for K in S: b[sum(P[K])].append(K)
        for I,J in product(S,repeat=2):
            for K in b[sum(P[I])+sum(P[J])]:
                if lr(P[I],P[J],P[K])==1: H.append((I,J,K))
    return H
def pt(g): return tuple(sum(g[i:]) for i in range(len(g)+1))
def cost(p): return sum(t*(t-1)//2 for t in Counter(p).values())
def drop(p,i): return p[:i]+p[i+1:]
def bound(d): return min(4,max(1,d+1))
H6,H8=horns(6),horns(8)
assert len(H6)==521 and len(H8)==8499
def matrix(B,H):
    idx=[np.array(s,dtype=int) for s in B]
    return np.stack([idx[0][list(I)].sum(0)+idx[1][list(J)].sum(0)-idx[2][list(K)].sum(0) for I,J,K in H])
seed=[]; seedmask=[]
ps=[pt(tuple(heights.count(i) for i in range(5)))
    for w in range(1,3) for heights in combinations_with_replacement(range(5),w)]
for a,b,c in product(ps,repeat=3):
    off,r=divmod(sum(a)+sum(b)-sum(c),6)
    if r or off<0: continue
    n=tuple(t+off for t in c)
    if lr(a,b,n)<2: continue
    seed.append((a,b,n))
    seedmask.append(sum(1<<(5*k+i) for k,v in enumerate((a,b,n)) for i in range(5) if v[i]>v[i+1]))
SH=matrix(tuple(np.array([b[k] for b in seed]).T for k in range(3)),H6).T
assert SH.min()>=0
print("Exact nonrigid rank-six seeds (normalized width <=2 per side):",len(seed),flush=True)

eye=np.eye(22,dtype=np.int64); one=eye[-1]; zero=0*one
L=[sum(eye[i:7],start=zero) for i in range(8)]
U=[sum(eye[7+i:14],start=zero) for i in range(8)]
ng=list(eye[14:21]); ng[1]=ng[1]+eye[8]
N=[L[0]+U[1]-one-sum(ng[:i],start=zero) for i in range(8)]
P=L,U,N
tr=sum(L)+sum(U)-sum(N)
F=np.vstack((tr,-tr,N[-1],L[0]-5*one,U[0]-5*one,N[0]-N[-1]-5*one,
             matrix(P,H8)-np.array([1 if len(I) in (1,7) else 2 for I,J,K in H8])[:,None]*one))
H0=matrix((L[2:],U[2:],N[2:]),H6)
inc=np.array([[int(i in I) for i in range(6)] for I,J,K in H6])
weyls=[(i,j,i+j-7) for i,j in product(range(8),repeat=2) if i+j>=7]
weyl=np.stack([N[k]-L[i]-U[j]-one for i,j,k in weyls])
E=[(i,j,i+j-6) for i in range(1,7) for j in range(7) if i+j>=6]
def par(e):
    i,j,k=e
    return i+1,j+int(j!=0),k+1 if k else (0 if j==0 else 1)
ties=[weyl[weyls.index(par(e))] for e in E]
diff=[np.vstack((weyl-r,r,-r)) for r in ties]

# Combine d=4 and all d>=5: write pure gap = d + excess, d=4+v.
# Every generated y grows by v at s, so its ordered gaps cannot close.
def project(a,z,cols,s):
    m=a[:,cols].copy()
    m[:,cols.index(7)]+=a[:,s+1]
    return np.column_stack((m,a@z))
def profiles(k0,s,tied):
    k=tuple(4 if i==s else v for i,v in enumerate(k0)); A=pt(k)[1:]
    ix=tuple(i for i,v in enumerate(k) if v)
    ys=set()
    def put(y):
        if y[0]<=k[0] and all(A[i]+y[i]>=A[i+1]+y[i+1] for i in range(5)):
            ys.add(tuple(y))
    y=[0]*6; y[s]=4; put(y)
    for t in range(6):
        if t==s: continue
        v=y.copy(); v[s]-=1; v[t]+=1; put(v)
        for w in range(t,6):
            if w==s or (w==t and (t==tied or t not in ix)): continue
            z=v.copy(); z[s]-=1; z[w]+=1; put(z)
    marks={y:sum(bool(y[p] and sum(y[:p]) and y[p]<=k[p]+y[p-1] and
             all(v-int(i==p)<=k[i] for i,v in enumerate(y))) for p in range(1,6)) for y in ys}
    credit={i:sum(bool(y[i] and all(v<=k[j]+int(j==i+1) for j,v in enumerate(y))) for y in ys) for i in ix}
    return sorted(ys),[y for y in ys if marks[y]],sum(marks.values()),credit

pats=[(g,pt(g),cost(pt(g))) for g in product((0,1),repeat=7) if cost(pt(g))<=9]
uv=[(a,b) for a,b in product(pats,repeat=2) if a[0][0] and a[0][1] and not b[0][0] and b[0][1] and a[2]+b[2]<=13]
jobs=[]
for lg,_,lc in pats:
    if lg[0] or sum(lg)!=2: continue
    for ks in product(*[(1,2) if v else (0,) for v in lg[1:]]):
        ix=[i for i,v in enumerate(ks) if v]
        for s in ix:
            if ks[s]!=2: continue
            other=next(t for t in ix if t!=s)
            gg=(0,)+tuple(4 if i==s else t for i,t in enumerate(ks))
            l=pt(gg)
            a=list(l[1:]); a[other+1]+=1
            for ei,(i,j,k) in enumerate(E):
                if i-1 not in ix: continue
                ys,yp,b,cr=profiles(ks,s,i-1)
                if b!=3: continue
                for (ug,u,uc),(vg,n,vc) in uv:
                    if lc+uc+vc>13: continue
                    u7=u[:1]+u[2:]; v7=n[1:]
                    cb=(bound(10-cost(drop(l[1:],i))-cost(drop(u7,j))-cost(drop(v7,k)))
                        if i==other+1 else bound(15-cost(a)-cost(u7)-cost(v7)))
                    if cb>cr[other]: continue
                    z=np.array(gg+(2,)+ug[1:]+(0,0)+vg[2:]+(1,),dtype=np.int64)
                    cols=[i+1 for i in ix if ks[i]==2]+[7]+[7+i for i in range(1,7) if ug[i]]+[15]+[14+i for i in range(2,7) if vg[i]]
                    dmat=project(diff[ei],z,cols,s)
                    if np.any((dmat[:,:-1].max(1)<=0)&(dmat[:,-1]<0)): continue
                    jobs.append((s,ei,z,cols,ys,yp))
print("Unbounded d>=4: individual one-pure, baseline-three scenarios after Weyl comparisons:",len(jobs),flush=True)

proof=Counter(); outcomes=Counter(); examples={}; clausehist=Counter()
class Budget(Exception): pass
def run(job,deadline):
    s,ei,z,cols,ys,yp=job
    base=project(F,z,cols,s)
    tie=project(ties[ei][None,:],z,cols,s)[0]
    # All low profiles in ys are feasible. Use their tightest common
    # lower bound for each of the 521 affine forms, including pure s.
    q=project(H0,z,cols,s)
    q[:,cols.index(7)]+=inc[:,s]
    vals=np.array([inc@np.array(y) for y in ys]); least=vals.min(0)
    hh=q.copy(); hh[:,-1]+=least
    base=np.vstack((base,tie,-tie,hh))
    if np.any((base[:,:-1].max(1)<=0)&(base[:,-1]<0)): return "empty"
    # Express exact equalities implicitly. Do not lose needed lower
    # bounds when removing duplicate rows: take the smallest constant.
    rows=base
    selected={0,1,2,3,4,5,len(F),len(F)+1}
    def solve(chosen):
        if monotonic()>deadline: raise Budget
        ids=set(selected)
        eq=-hh[list(chosen)] if chosen else np.empty((0,rows.shape[1]),dtype=np.int64)
        while True:
            if monotonic()>deadline: raise Budget
            idx=sorted(ids); m=np.vstack((rows[idx],eq)); a=m[:,:-1]; c=m[:,-1]
            res=linprog([0]*a.shape[1]+[1],A_ub=-np.column_stack((a,np.ones(len(a)))),
                        b_ub=c,bounds=(0,None),method="highs")
            assert res.success
            if res.x[-1]>1e-8:
                w=[Fraction(float(-x)).limit_denominator(10000) for x in res.ineqlin.marginals]
                den=lcm(*(x.denominator for x in w))
                w=np.array([int(t*den) for t in w],dtype=np.int64)
                assert w.min()>=0 and (w@a).max()<=0 and w@c<0
                proof[np.count_nonzero(w)]+=1
                selected.update(idx[i] for i in np.flatnonzero(w[:len(idx)]))
                return None
            y=[Fraction(float(t)).limit_denominator(10000) for t in res.x[:-1]]
            den=lcm(*(t.denominator for t in y))
            num=np.array([int(t*den) for t in y]+[den],dtype=np.int64)
            assert num[:-1].min()>=0
            margin=rows@num
            if margin.min()>=0:
                assert not len(eq) or (eq@num).min()>=0
                return num
            new={int(j) for j in np.argsort(margin)[:8] if margin[j]<0}
            assert new-ids
            ids|=new
    witness=solve(())
    if witness is None: return "empty"
    # Usable seeds respect every possibly forced plateau. The affine
    # endpoint and EACH free direction are checked for weak ordering.
    clauses=set()
    for y in yp:
        first=np.stack(L[2:])+np.array(y)[:,None]*one
        first[s]+=eye[7]-2*one
        bb=[project(np.stack(v),z,cols,s) for v in (first,U[2:],N[2:])]
        gaps=np.vstack([v[:-1]-v[1:] for v in bb])
        assert gaps.min()>=0
        mask=sum(1<<int(i) for i in np.flatnonzero(gaps[:,-1]>0))
        v=inc@np.array(y)
        can=(v==least) & ~((hh[:,:-1].min(1)>=0)&(hh[:,-1]>0))
        # Also compare to the double-padded parent's strictness margin.
        can &= np.array([1 if len(I)==5 else 2 for I,J,K in H6])+v-4<=0
        # The last bound is uniform only when s is in I; otherwise the
        # growing delta2 further decreases it (v<=2 for those I).
        assert all((inc[j,s] or v[j]<=2) for j in range(len(H6)))
        for k,m in enumerate(seedmask):
            if m&~mask: continue
            cl=frozenset(map(int,np.flatnonzero(can & (SH[k]>0))))
            if not cl: return "nonrigid"
            clauses.add(cl)
    if not clauses: return "survives"
    # The same affine hh[j] applies to all profiles attaining least[j].
    minimal=[]
    for c in sorted(clauses,key=len):
        if not any(t<=c for t in minimal): minimal.append(c)
    clausehist[min(map(len,minimal))]+=1
    bad=set()
    def search(chosen,point):
        pending=[c for c in minimal if not chosen.intersection(c)]
        if not pending: return point
        # If an actual feasible point already hits every clause, stop.
        zeros=set(map(int,np.flatnonzero(hh@point==0)))
        if all(c&zeros for c in pending): return point
        choices=min((c-bad for c in pending),key=len)
        for j in sorted(choices,key=lambda j:(j not in zeros,j)):
            ch=chosen|{j}
            p=point if j in zeros else solve(ch)
            if p is None:
                if not chosen: bad.add(j)
                continue
            result=search(ch,p)
            if result is not None: return result
        return None
    w=search(frozenset(),witness)
    if w is None: return "nonrigid"
    if "survives" not in examples:
        den=int(w[-1]); zz=z*den; zz[cols]+=w[:-1]; zz[s+1]+=w[cols.index(7)]
        sample=tuple(tuple(int(t@zz) for t in side) for side in P)
        examples["survives"]=(E[ei],s,den,sample)
    return "survives"

for it,job in enumerate(jobs):
    if monotonic()-start>258: break
    try: ans=run(job,min(start+267,monotonic()+2.2))
    except Budget: ans="per-cell budget"
    outcomes[ans]+=1
    if (it+1)%100==0: print("processed",it+1,dict(outcomes),flush=True)
print("Completed prefix:",sum(outcomes.values()),"/",len(jobs),"decisions:",dict(outcomes))
print("Farkas sizes:",sorted(proof.items()),"shortest necessary tie clause:",sorted(clausehist.items()))
print("First surviving rational sample, if any:",examples)
```
