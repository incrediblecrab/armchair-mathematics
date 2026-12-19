```python
from itertools import combinations, combinations_with_replacement
from collections import Counter, defaultdict
from fractions import Fraction
from functools import reduce
from math import gcd, lcm
import time
import numpy as np
from scipy.optimize import linprog

start = time.monotonic()

def lr(a,b,c,cap=10,rows=False):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)):
        return [] if rows else 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    grid=[[0]*z for z in c]; used=[0]*len(b); n=0; out=[]
    def visit(k):
        nonlocal n
        if k==len(cells):
            n+=1
            if rows: out.append(tuple(tuple(row[l:]) for row,l in zip(grid,a)))
            return
        i,j=cells[k]
        lo=grid[i-1][j]+1 if i else 1
        hi=grid[i][j+1] if j+1<c[i] else len(b)
        for t in range(lo-1,min(hi,i+1)):
            if used[t]>=b[t] or (t and used[t]>=used[t-1]): continue
            grid[i][j]=t+1; used[t]+=1
            visit(k+1); used[t]-=1
            if n==cap: return
    visit(0)
    return out if rows else n

def mask(I): return sum(1<<(j-1) for j in I)
horn=[]
for r in range(1,8):
    S=list(combinations(range(1,9),r))
    P={i:tuple(x-j for j,x in reversed(list(enumerate(i,1)))) for i in S}
    by=defaultdict(list)
    for i in S: by[sum(P[i])].append(i)
    for ix,i in enumerate(S):
        for j in S[ix:]:
            for k in by[sum(P[i])+sum(P[j])]:
                if lr(P[i],P[j],P[k],2)!=1: continue
                horn.append((mask(i),mask(j),mask(k)))
                if i!=j: horn.append((mask(j),mask(i),mask(k)))
horn.sort(key=lambda t:t[2])
I,J,K=np.array(horn).T
assert len(I)==8499
U,ix=np.unique(K,return_index=True)
assert np.array_equal(U,np.arange(1,255))
subset=np.array([[(m>>j)&1 for m in range(256)] for j in range(8)],dtype=np.int16)
P=[tuple((m>>j).bit_count() for j in range(8)) for m in range(128)]
ps=np.array(P,dtype=np.int16)@subset
blocks=[tuple(Counter(p).values()) for p in P]
cost=[sum(z*(z-1)//2 for z in B) for B in blocks]
rev=[int(f"{m:07b}"[::-1],2) for m in range(128)]
def canon(p): return min(tuple(sorted(p)),tuple(sorted(rev[m] for m in p)))
pats=[p for p in combinations_with_replacement(range(128),3)
      if sum(cost[m] for m in p)==13 and p==canon(p)]
assert len(pats)==10933

# Decide strict feasibility first. An LP status is never the certificate.
# Accept only an integer point positive on all rows, or nonnegative integer
# row multipliers with zero vector sum and at least one positive multiplier.
rev8=np.array([int(f"{m:08b}"[::-1],2) for m in range(256)])
N=np.array([[8*(m&((1<<j)-1)).bit_count()-m.bit_count()*j for j in range(1,8)]
            for m in range(256)],dtype=np.int16)
H=np.column_stack((N[I],N[J],N[rev8[K]]))
D=np.array([[(m>>j)&1 for j in range(7)] for m in range(128)],dtype=np.int16)
ac=np.zeros_like(D)
for m in range(128):
    ac[m,D[m].astype(bool)]=[a+b for a,b in zip(blocks[m],blocks[m][1:])]
contrib=[ac@H[:,7*k:7*k+7].T for k in range(3)]
strict=set(); excluded={}; extra=0
for p in pats:
    sl=sum(contrib[k][m] for k,m in enumerate(p))
    if sl.min()>0:
        strict.add(p); continue
    cols=np.flatnonzero(np.concatenate([D[m] for m in p]))
    A=np.vstack([H[:,cols],np.eye(len(cols),dtype=np.int16)]).astype(np.int32)
    shortlist=np.r_[np.flatnonzero(sl<=0),np.arange(len(H),len(A))]
    for inds in (shortlist,np.arange(len(A))):
        V=A[inds]
        res=linprog([0]*len(cols)+[1],
                    A_ub=np.column_stack((-V,-np.ones(len(V)))),
                    b_ub=-np.ones(len(V)),
                    bounds=[(None,None)]*len(cols)+[(0,None)],method="highs")
        assert res.success
        if res.fun<0.5:
            x=np.rint(res.x[:-1]*100000).astype(np.int64)
            if np.all(A@x>0):
                strict.add(p); extra+=1; break
            continue
        keep=np.flatnonzero(-res.ineqlin.marginals>1e-10)
        fs=[Fraction(float(-res.ineqlin.marginals[k])).limit_denominator(10**7) for k in keep]
        den=lcm(*(q.denominator for q in fs))
        z=[int(q*den) for q in fs]
        g=reduce(gcd,z); z=[v//g for v in z]
        assert min(z)>0 and all(sum(v*int(V[k,j]) for k,v in zip(keep,z))==0
                                for j in range(len(cols)))
        excluded[p]=[(int(inds[k]),v) for k,v in zip(keep,z)]
        break
    assert p in strict or p in excluded
print("exact feasibility:",len(strict),"strict orbits;",len(excluded),"Farkas exclusions;",
      extra,"strict not witnessed by adjacent-block sums")
print("Farkas support sizes",sorted(Counter(map(len,excluded.values())).items()))
if excluded:
    p,cert=next(iter(excluded.items()))
    print("sample zero-sum certificate",p,[(horn[j] if j<len(H) else ('gap',j-len(H)),v) for j,v in cert],
          "(Horn subsets are low-bit-first masks of ordinary I,J,K)",flush=True)

# Compute the ENTIRE degree-one Hilbert basis slice in which two of the
# three invariant weights have only unit positive gaps. Any closed
# residual would have to vanish on both those sides; tensoring two
# trivial SL8 weights forces the third residual weight to vanish as well.
# Thus every strict point enumerated here is indecomposable. Conversely,
# permute the two unit sides to the inputs. The largest possible output
# part is lambda_1+mu_1 <=14 by the rank-one Horn bound, so the following
# enumeration has NO excess, size, or dilation cutoff within this slice.
byshape=defaultdict(list)
for z in combinations_with_replacement(range(15),8):
    size=sum(z)
    if size>56: continue
    cc=sum(a*(a-1)//2 for a in Counter(z).values())
    if cc<=13: byshape[size,cc].append(z[::-1])
groups={k:np.array(v,dtype=np.int16) for k,v in byshape.items()}
del byshape
pairs=defaultdict(list)
for a,b in combinations_with_replacement(range(128),2):
    target=(sum(P[a])+sum(P[b]),13-cost[a]-cost[b])
    if target in groups: pairs[target].append((a,b))

coverage=Counter(); coeffs=Counter(); excess=Counter()
largest=None; weakest=None; low=[]
for key,ab in pairs.items():
    shapes=groups[key]
    ss=shapes@subset[:,1:255]
    for a,b in ab:
        # Minimum over every Horn pair giving the same output subset K.
        upper=np.minimum.reduceat(ps[a,I]+ps[b,J],ix)-1
        for nuarr in shapes[np.all(ss<=upper,axis=1)]:
            nu=tuple(map(int,nuarr))
            cg=tuple(nu[i]-nu[i+1] for i in range(6,-1,-1))
            c=sum(1<<j for j,v in enumerate(cg) if v)
            p=canon((a,b,c))
            assert p in strict
            if max(cg)<=1:
                if (a,b,c)!=p: continue
            elif (a,b,cg)>(*sorted((rev[a],rev[b])),cg[::-1]):
                continue
            # The nonbinary side, if any, is distinguished, so the last
            # comparison removes precisely simultaneous-duality duplicates.
            aa,bb=sorted((P[a],P[b]),key=sum,reverse=True)
            tr=(aa,bb,nu)
            n=lr(*tr)
            e=sum(cg)-c.bit_count()
            coverage[p]+=1; coeffs[n]+=1; excess[e]+=1
            if weakest is None or n<weakest[0]: weakest=(n,p,e,tr)
            if largest is None or e>largest[0]: largest=(e,p,n,tr)
            if n<4: low.append((p,tr,n))
print("one-sided-excess degree-one generators, modulo full tensor symmetry:",sum(coeffs.values()))
print("orbits hit",len(coverage),"of",len(strict),"strict; generators per hit orbit min/max",
      min(coverage.values()),max(coverage.values()))
print("by excess",sorted(excess.items()),"by coefficient (10 means >=10)",sorted(coeffs.items()))
print("below four",len(low),low[:5])
print("largest excess",largest)
print("weakest",weakest,"four tableaux",lr(*weakest[3],cap=4,rows=True))
print("elapsed",round(time.monotonic()-start,1))
```
