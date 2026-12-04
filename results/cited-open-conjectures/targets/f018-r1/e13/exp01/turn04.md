```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from fractions import Fraction
from math import comb, inf
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp

T = ((0,2),(2,4),(0,4),(4,6),(0,6),(6,8))
S = ((1,3),(3,5),(5,7),(1,7),(3,7),(1,8))
zero = (0,)*6
def edge(i,j):
    return min(i,j),max(i,j)
P = {edge(i,(i+1)%9):{zero:1} for i in range(9)}
for j,E in enumerate(T):
    P[E] = {tuple(int(k==j) for k in range(6)):1}

# Compute the actual Laurent dictionaries by dividing Ptolemy relations
# only by initial diagonals, hence only by Laurent monomials.
while not all(E in P for E in S):
    old = len(P)
    for i,k in combinations(range(9),2):
        if (i,k) in P:
            continue
        for t,(j,l) in enumerate(T):
            if not (i<j<k<l or j<i<l<k):
                continue
            sides = (edge(i,j),edge(k,l),edge(i,l),edge(j,k))
            if not all(e in P for e in sides):
                continue
            d = Counter()
            for a,b in (sides[:2],sides[2:]):
                for x,c in P[a].items():
                    for y,v in P[b].items():
                        d[tuple(x[g]+y[g]-(g==t) for g in range(6))] += c*v
            P[i,k] = d
            break
    assert len(P)>old

pref = ((-1,-1,1,0,0,0),(0,-1,0,-1,0,0),(0,-1,0,-1,0,-1),
        (-1,0,0,0,0,-1),(0,-1,0,0,0,-1),(-1,0,0,0,0,0))
group,loads = [],[]
for g,E in enumerate(S):
    for x in P[E]:
        a,b,c,d,e,f = (x[t]-pref[g][t] for t in range(6))
        v = f-a-c
        row = (b-v,a,v,d,f,e+d+f)
        assert min(row)>=0
        group.append(tuple(int(t==g) for t in range(6)))
        loads.append(row)

G = np.array(group,dtype=np.int64).T
H = np.array(loads,dtype=np.int64).T
A,m,n,B,C,F = G
i,alpha,beta,gamma,delta,eps = H
pool = (m+n-gamma,A+B+F-alpha,B+C+n-delta)
slot = (i-gamma,beta-m-n+i-C,eps-m-n+i)
K = gamma+delta-n
Z = np.zeros(G.shape[1],dtype=np.int64)
V = np.vstack((G,H))
both = np.hstack((-V,V))
match = [0]*6+[2,0,0,0,0,0]

def contexts():
    for ds in product(range(4),repeat=3):
        d,e,f = ds
        if not any(ds):
            continue
        fixed = [None]
        if d and f:
            total = 5-d-f
            fixed = [(m,n,B,total-m-n-B) for m in range(total+1)
                     for n in range(total-m+1) if m+n>=2
                     for B in range(total-m-n+1)]
        choices = [([None] if not h else range(-4,-h) if j<2 else range(1,5-h))
                   for j,h in enumerate(ds)]
        for fix in fixed:
            for q in product(*choices):
                if fix and not 1<=q[0]+fix[0]+fix[1]+d<=fix[0]+fix[1]-1:
                    continue
                yield ds,q,fix

def bn(a,b):
    return comb(a,b) if 0<=b<=a else 0

parts = []
for h in range(6):
    for j in range(6-h):
        for k in range(6-h-j):
            l = 5-h-j-k
            for z,p,r in product(range(j+k+1),range(l+1),range(h+k+1)):
                top = (0,0,z+p,r,l-p)
                bot = (-h-z-p,h+k-r,h+z+p,h+k,0)
                parts.append(((h,j,k,l),top,bot,comb(j+k,z)*comb(l,p)*comb(h+k,r)))

def survives(ds,q,fix,step):
    for (h,j,k,l),t,b,_ in parts:
        if fix:
            m,n,B,C = fix
            if h>m or j>B or k>C or not 0<=m+n+ds[0]+b[0]<=n:
                continue
        if all(not ds[x] or 0<=q[x]+step+b[x+2]<=t[x+2]-ds[x] for x in range(3)):
            return True
    return False

def pick_center(ds,q,fix):
    # MILP only proposes two term selections; all returned data are
    # checked as integers. No conclusion relies on a solver rejection.
    left,lo,hi = [],[],[]
    def add(v,l,h):
        left.append(np.r_[v,Z])
        lo.append(l)
        hi.append(h)
    add(K,5,5)
    for j,d in enumerate(ds):
        if d:
            add(pool[j],-d,-d)
            add(slot[j],q[j]-1,q[j]-1)
        else:
            add(pool[j],0,inf)
    if fix:
        for v,c in zip((m,n,B,C),fix):
            add(v,c,c)
    X = np.vstack([both,*left])
    lb,ub = np.array(match+lo),np.array(match+hi)
    res = milp(np.ones(X.shape[1]),integrality=np.ones(X.shape[1]),
               bounds=Bounds(0,inf),constraints=LinearConstraint(X,lb,ub),
               options={"time_limit":2.0,"mip_rel_gap":0.0})
    if res.x is None:
        return None,res.status
    x = np.rint(res.x).astype(np.int64)
    assert min(x)>=0 and np.all(lb<=X@x) and np.all(X@x<=ub)
    x = x[:G.shape[1]]
    pw = tuple(map(int,G@x))
    load = list(map(int,H@x))
    load[0] += 1
    return (pw,tuple(load)),res.status

def center_seed(pw,load):
    i,a,b,g,d,e = load
    norm = (a,i+b,d-a-b,g,e-g-d,d)
    return tuple(norm[j]+sum(pw[t]*pref[t][j] for t in range(6)) for j in range(6))

def direct(pw,center):
    fac = [P[E] for E,p in zip(S,pw) for _ in range(p)]
    fac.sort(key=len)
    lo,hi = [zero]*(len(fac)+1),[zero]*(len(fac)+1)
    for t in reversed(range(len(fac))):
        lo[t] = tuple(lo[t+1][j]+min(x[j] for x in fac[t]) for j in range(6))
        hi[t] = tuple(hi[t+1][j]+max(x[j] for x in fac[t]) for j in range(6))
    @lru_cache(None)
    def rec(t,q):
        if any(v<l or v>h for v,l,h in zip(q,lo[t],hi[t])):
            return 0
        if t==len(fac):
            return 1
        return sum(c*rec(t+1,tuple(a-b for a,b in zip(q,x))) for x,c in fac[t].items())
    out = tuple(rec(0,tuple(v+(s if j==1 else 0) for j,v in enumerate(center))) for s in (-1,0,1))
    rec.cache_clear()
    return out

def allocation(pw,load,step):
    A,m,n,B,C,F = pw
    i,a,b,g,d,e = load
    i += step
    tops = (n,A,m+n-g,A+B+F-a,B+C+n-d)
    base = (g,a-5,i-g,b-m-n+i-C,e-m-n+i)
    ans = 0
    for marks,top,bot,w in parts:
        for power,mark in zip((m,B,C,F),marks):
            w *= bn(power,mark)
            if not w:
                break
        if w:
            for x,y,s,t in zip(tops,top,base,bot):
                w *= bn(x+y,s+t)
                if not w:
                    break
        ans += w
    return ans

stat = defaultdict(lambda:[0,0,0])
reject = Counter()
best = None
best35 = None
maxdeg = 0
powers = set()
for ds,q,fix in contexts():
    if not all(survives(ds,q,fix,s) for s in (-1,1)):
        continue
    idx = tuple(j+3 for j,d in enumerate(ds) if d)
    st = stat[idx]
    st[0] += 1
    got,status = pick_center(ds,q,fix)
    if got is None:
        reject[idx,status] += 1
        continue
    pw,load = got
    center = center_seed(pw,load)
    triple = direct(pw,center)
    lifted = tuple(allocation(pw,load,s) for s in (-1,0,1))
    assert triple==lifted,(pw,ds,q,center,triple,lifted)
    L,M,R = triple
    assert L>0 and R>0
    det = M*M-L*R
    st[1] += 1
    st[2] += int(det>0)
    powers.add(pw)
    maxdeg = max(maxdeg,sum(pw))
    ex = (Fraction(M*M,L*R),pw,center,triple,det,ds,q)
    if best is None or ex[0]<best[0]:
        best = ex
    if 3 in idx and 5 in idx and (best35 is None or ex[0]<best35[0]):
        best35 = ex
    if det<0:
        print("PTOLEMY-VERIFIED COUNTEREXAMPLE",ex,flush=True)
        break
print("indices: symbolic survivor slots, Ptolemy-verified slots, strict passes")
for idx,s in sorted(stat.items()):
    print(idx,*s)
print("solver non-witnesses (not used as exclusions)",dict(reject))
print("distinct powers",len(powers),"max tested total degree",maxdeg)
print("least observed ratio, powers, seed center, triple, determinant, deficits, slots:",best)
print("simultaneously negative T3,T5 example:",best35)
```
