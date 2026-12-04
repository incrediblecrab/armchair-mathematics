```python
from itertools import combinations, permutations
from functools import cache
from fractions import Fraction
from math import gcd, lcm
from collections import Counter
import time
import numpy as np
from scipy.optimize import linprog

# Classify faces rather than guessing fiber dimension from the flag statistic.
# On a strict Horn face, any rational boundary supported on a subset of its
# positive gaps can be subtracted after sufficiently large dilation. Thus a
# lower bound on fiber dimension propagates upwards, even from a nonstrict seed.
start=time.monotonic()
@cache
def lr2(p,q,v):
    if any(x>y for x,y in zip(p,v)) or any(x>y for x,y in zip(q,v)): return 0
    cells=[(i,j) for i in range(len(v)) for j in range(v[i],p[i],-1)]
    used=[0]*len(q); val={}; hits=0
    def visit(k):
        nonlocal hits
        if k==len(cells):
            hits+=1
            return
        i,j=cells[k]
        for x in range(val.get((i-1,j),-1)+1,val.get((i,j+1),i)+1):
            if used[x]==q[x] or (x and used[x]==used[x-1]): continue
            used[x]+=1; val[i,j]=x
            visit(k+1)
            used[x]-=1; del val[i,j]
            if hits==2: return
    visit(0)
    return hits

H=[]
for r in range(1,8):
    by={}
    for I in combinations(range(8),r):
        p=tuple(i-j for j,i in reversed(tuple(enumerate(I))))
        by.setdefault(sum(p),[]).append((I,p))
    @cache
    def coeff(I):
        return tuple(8*sum(i<k for i in I)-r*k for k in range(1,8))
    for a,L in by.items():
        for b,Q in by.items():
            for I,p in L:
                for J,q in Q:
                    for K,t in by.get(a+b,()):
                        if lr2(p,q,t)==1:
                            H.append(coeff(I)+coeff(J)+coeff(tuple(7-k for k in K)))
H=np.array(H,dtype=np.int64)
assert len(H)==8499
Hs=set(map(tuple,H.tolist()))
assert all(row[7:14]+row[:7]+row[14:] in Hs and row[7:]+row[:7] in Hs and
           row[:7][::-1]+row[7:14][::-1]+row[14:][::-1] in Hs for row in Hs)
N=1<<21; FULL=N-1
bits=1<<np.arange(21,dtype=np.int64)
def mask(x): return int((x>0)@bits)
def pack(t): return t[0]|(t[1]<<7)|(t[2]<<14)
def triple(w): return w&127,(w>>7)&127,w>>14
rev=[int(f'{i:07b}'[::-1],2) for i in range(128)]
@cache
def orb(w):
    t=triple(w)
    return tuple(sorted({pack(p) for z in (t,tuple(rev[i] for i in t)) for p in permutations(z)}))
def close(s,up):
    a=np.zeros(N,dtype=np.bool_)
    if s: a[list(s)]=True
    for j in range(21):
        h=a.reshape(-1,2,1<<j)
        if up: h[:,1]|=h[:,0]
        else: h[:,0]|=h[:,1]
    return a
def mins(a):
    keep=a.copy()
    for j in range(21):
        h=a.reshape(-1,2,1<<j)
        keep.reshape(-1,2,1<<j)[:,1]&=~h[:,0]
    return np.flatnonzero(keep)
def rational(v):
    f=[Fraction(float(z)).limit_denominator(10**7) for z in v]
    d=lcm(*(z.denominator for z in f))
    z=[a.numerator*(d//a.denominator) for a in f]
    return np.array(z,dtype=object if max(map(abs,z),default=0)>10**10 else np.int64),d
bad={FULL^mask(v) for v in H}; good=set()
def classify(w):
    J=[i for i in range(21) if w>>i&1]
    T=np.ascontiguousarray(H[:,J]); x=np.ones(len(J),dtype=np.int64); active=set()
    while True:
        slack=T@x
        if min(slack)>0:
            return True,sum(1<<j for j,z in zip(J,x) if z)
        kk=np.flatnonzero(slack<=0); active.update(map(int,kk[np.argsort(slack[kk],kind='stable')[:40]]))
        ix=np.array(sorted(active)); A=T[ix]
        sol=linprog(np.r_[np.zeros(len(J)),1.],A_ub=-np.column_stack([A,np.ones(len(A))]),
                    b_ub=-np.ones(len(A)),bounds=(0,None),method='highs-ds')
        assert sol.success
        if sol.fun>.5:
            y,_=rational(-sol.ineqlin.marginals)
            u=y@H[ix]
            assert min(y)>=0 and sum(y)>0 and all(u[j]<=0 for j in J)
            return False,FULL^mask(u)
        x=np.rint(sol.x[:-1]*10**6).astype(np.int64)
        assert np.all(x>=0) and np.min(A@x)>0
while True:
    impossible=close(bad,False); strict=close(good,True)
    assert not np.any(impossible & strict)
    roots=mins(~(impossible|strict))
    if not len(roots):break
    for w in map(int,roots):
        if w!=orb(w)[0]:continue
        yes,cert=classify(w)
        (good if yes else bad).update(orb(cert))
assert strict.sum()==1286665
print("exact strict support classification reproduced",int(strict.sum()),"elapsed",round(time.monotonic()-start,1),flush=True)

V=[(i,j) for i in range(9) for j in range(9-i)]
idx={p:i for i,p in enumerate(V)}
dirs=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def add(p,d,k=1):return p[0]+k*d[0],p[1]+k*d[1]
inc=[[-1]*6 for p in V]
eye=np.eye(45,dtype=np.int64); R=[]
for a,b in zip(dirs[:3],dirs[1:4]):
    for t,p in enumerate(V):
        x,y=add(p,a),add(p,b); z=add(x,b)
        if x not in idx or y not in idx or z not in idx:continue
        e=dirs.index((y[0]-x[0],y[1]-x[1]))
        inc[idx[x]][e]=inc[idx[y]][(e+3)%6]=len(R)
        R.append(eye[idx[x]]+eye[idx[y]]-eye[t]-eye[idx[z]])
R=np.array(R)
inter=[i for i,(x,y) in enumerate(V) if x*y and x+y<8]
interior=R[:,inter].tolist()
bal=[]
for i in inter:
    n=inc[i]
    for j in range(3):
        a,b,c,d=(n[h%6] for h in (j,j+1,j+3,j+4))
        assert np.array_equal(R[a]+R[b],R[c]+R[d])
        bal.append(((1<<a)|(1<<b),(1<<c)|(1<<d)))
gapmask=[]
for p,d in zip([(0,0),(8,0),(0,8)],[(1,0),(-1,1),(0,-1)]):
    for j in range(1,8):
        x=idx[add(p,d,j)]
        h=[r for r in inc[x] if r!=-1]
        assert len(h)==2 and np.array_equal(R[h].sum(0),2*eye[x]-eye[idx[add(p,d,j-1)]]-eye[idx[add(p,d,j+1)]])
        gapmask.append(sum(1<<r for r in h))
tab=[[0]*128 for _ in range(3)]
for k in range(3):
    for i in range(128):
        for j in range(7):
            if not (i>>j&1):tab[k][i]|=gapmask[7*k+j]
def flags(w):
    t=triple(w)
    m=tab[0][t[0]]|tab[1][t[1]]|tab[2][t[2]]
    while True:
        old=m
        for a,b in bal:
            if a&m==a:m|=b
            if b&m==b:m|=a
        if m==old:return m
def indices(m):
    while m:
        k=m&-m;yield k.bit_length()-1;m^=k
def rank_exact(rows):
    echelon={}
    for b in rows:
        a=b.copy()
        for i in range(21):
            if not a[i]:continue
            if i not in echelon:
                echelon[i]=a;break
            row=echelon[i];g=gcd(a[i],row[i]);u,v=row[i]//g,a[i]//g
            a=[u*x-v*y for x,y in zip(a,row)]
            g=gcd(*a)
            if g>1:a=[x//g for x in a]
    return len(echelon)
def dihedral(w):
    t=triple(w);s=tuple(rev[x] for x in t[::-1])
    return {pack(z[i:]+z[:i]) for z in (s,t) for i in range(3)}
def penalty(w):
    k=v=0
    for j in range(1,9):
        if j==8 or w>>(j-1)&1:
            v+=(j-k)*(j-k-1)//2;k=j
    return v
eq=np.array([penalty(i) for i in range(128)],dtype=np.int8)
ws=np.arange(N,dtype=np.int32)
stat=21-eq[ws&127]-eq[(ws>>7)&127]-eq[ws>>14]
print("strict pattern counts by flag statistic",dict(sorted(Counter(stat[strict].tolist()).items())),flush=True)

# Exact fixed-boundary upper bounds on all small-statistic supports. A
# modular lower bound on row rank is enough; refine mismatches over Q.
mod2=[sum((x&1)<<i for i,x in enumerate(z)) for z in interior]
def rank2(m):
    basis=[0]*21;d=0
    for k in indices(m):
        z=mod2[k]
        while z:
            p=z.bit_length()-1
            if not basis[p]:
                basis[p]=z;d+=1;break
            z^=basis[p]
    return d
upper=Counter();over=[]
for w in map(int,np.flatnonzero(strict & (stat<=2))):
    orbit=dihedral(w)
    if w!=min(orbit):continue
    m=flags(w); d=21-rank2(m); s=int(stat[w])
    if d!=s:d=21-rank_exact(interior[j] for j in indices(m))
    upper[s,d]+=len(orbit)
    if d>s:over.append((w,d,len(orbit)))
print("small-statistic exact or certified upper bounds (stat,bound)",dict(sorted(upper.items())),
      "over-stat reps",[(triple(w),d,n) for w,d,n in over[:12]],flush=True)

# Lower bounds: solve one homogeneous real hive problem per minimal support
# orbit, then integerize and check the returned hive and its tight-row rank.
free=[i for i,p in enumerate(V) if p not in ((0,0),(1,0),(0,1))]
B=R[:,free]
I=np.eye(84)
A=np.column_stack([-B,I])
objective=np.r_[np.zeros(42),-np.ones(84)]
bounds=[(None,None)]*42+[(0,1)]*84
@cache
def dimension_witness(w):
    m=flags(w)
    J=list(indices(m))
    E=np.column_stack([B[J],np.zeros((len(J),84))]) if J else None
    sol=linprog(objective,A_ub=A,b_ub=np.zeros(84),A_eq=E,b_eq=np.zeros(len(J)) if J else None,
                bounds=bounds,method='highs-ds')
    assert sol.success
    h,den=rational(sol.x[:42])
    slack=B@h
    assert min(slack)>=0 and all(slack[j]==0 for j in J)
    for j in range(21):
        if not (w>>j&1):assert all(slack[k]==0 for k in indices(gapmask[j]))
    d=21-rank_exact(interior[i] for i in np.flatnonzero(slack==0))
    return d
for threshold in (3,2,1):
    target=strict & (stat>=threshold)
    roots=list(map(int,mins(target)))
    reps=[w for w in roots if w==orb(w)[0]]
    covered=set(); misses=[];hist=Counter()
    for w in reps:
        d=dimension_witness(w);hist[d]+=len(orb(w))
        if d>=threshold:covered.update(orb(w))
        else:misses.append((triple(w),d))
    proven=close(covered,True)
    print("dimension >=",threshold,"minimal patterns",len(roots),"orbits",len(reps),
          "verified lower bounds there",dict(sorted(hist.items())),
          "targets",int(target.sum()),"uncovered",int((target&~proven).sum()),
          "first misses",misses[:12],"elapsed",round(time.monotonic()-start,1),flush=True)
```
