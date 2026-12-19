```python
from math import comb
from fractions import Fraction as Fr
from functools import lru_cache
from collections import Counter
import numpy as np
from scipy.optimize import linprog

# A witness class (rank, quota miss, arm, cut length) may contain
# arbitrarily many generators. Compare the union, not the sum, of their
# increasing path events within each outsider layer.
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@lru_cache(None)
def cut(n,k,s,h):
    return tuple(C(k,j)*C(n-k,s-j) if j>=h else 0 for j in range(k+1))

@lru_cache(None)
def couple(n,k,s,t,h):
    assert 0<=s<=t<=n
    a,b = cut(n,k,s,h),cut(n,k,t,h)
    A,B = sum(a),sum(b)
    if not A:
        return
    assert B
    for j in range(k+1):
        assert sum(a[:max(0,j+1-t+s)])*B <= sum(b[:j+1])*A <= sum(a[:j+1])*B

def vol(side,k,h,a,b):
    if side==0:
        return sum(cut(30,k,a,h))*C(32,b)
    return C(30,a)*sum(cut(32,k,b,h))

def model(r,d,side,k):
    x = max(21,r-10)-d
    y = r-x
    a,b = 30-x,y
    h = (k+2*d+1)//2
    if not (0<=a<=30 and 0<=b<=32) or not vol(side,k,h,a,b):
        return
    M = [vol(side,k,h-z,a-z,b-z) for z in range(d) if min(a,b)>=z]
    K = [[] for _ in M]
    for xp in range(21,31):
        for yp in range(11):
            t = max(42-x-xp,y+yp-20)
            for z in range(len(M)):
                if z>=t:
                    K[z].append(0)
                else:
                    couple((30,32)[side],k,(a-z,b-z)[side],(xp,32-yp)[side],h-z)
                    K[z].append(vol(side,k,h-z,xp,32-yp))
    if len(M)==1:
        q = Fr(M[0],sum(K[0]))
    else:
        rays = {(1,0),(0,1)} | {(b0,a0) for a0,b0 in zip(*K) if a0 and b0}
        q = max(Fr(i*M[0]+j*M[1],sum(max(i*l,j*v) for l,v in zip(*K))) for i,j in rays)
    return q,M,K

models = {}
for r in range(63):
    for d in (1,2):
        for s,n in enumerate((30,32)):
            for k in range(1,n+1):
                g = (r,d,s,k)
                m = model(*g)
                if m:
                    models[g] = m
order = sorted(models,key=lambda g:-models[g][0])
# If q1+q2<=1, loss_union>=max(loss1,loss2) suffices even for
# arbitrarily many generators in either witness class.
hard = []
for i,g in enumerate(order):
    for h in order[:i]:
        if models[g][0]+models[h][0]>1:
            hard.append((g,h))
        else:
            break
print("classes",len(order),"pairs needing a joint certificate",len(hard),
      "constituent classes",len(set(t for pair in hard for t in pair)),flush=True)

def dual(gs):
    # For every product (x',y') row, assign fractions to the different
    # outsider layers/classes. A row can pay all those fractions because
    # each individual required deletion count is <= the union count.
    M,K=[],[]
    for g in gs:
        _,m,k = models[g]
        M.extend(m)
        K.extend(k)
    nv = len(M)
    edges = [(i,j) for i in range(nv) for j in range(110) if K[i][j]]
    N = len(edges)
    rows = sorted({j for _,j in edges})
    ix = {j:i+nv for i,j in enumerate(rows)}
    A = np.zeros((nv+len(rows),N+1))
    A[:nv,-1] = 1
    for e,(i,j) in enumerate(edges):
        A[i,e] = -K[i][j]/M[i]
        A[ix[j],e] = 1
    c = np.zeros(N+1)
    c[-1] = -1
    sol = linprog(c,A_ub=A,b_ub=[0]*nv+[1]*len(rows),bounds=(0,None),method="highs")
    assert sol.success
    # Numerical LP proposes an allocation only; every accepted bound is
    # recomputed from feasible integer row allocations.
    den = 10**10
    alloc = [max(0,round(float(x)*den)) for x in sol.x[:-1]]
    for j in rows:
        es = [e for e,(_,jj) in enumerate(edges) if jj==j]
        overflow = sum(alloc[e] for e in es)-den
        if overflow>0:
            e = max(es,key=lambda e:alloc[e])
            alloc[e] -= overflow
        assert min(alloc[e] for e in es)>=0 and sum(alloc[e] for e in es)<=den
    paid = [0]*nv
    for v,(i,j) in zip(alloc,edges):
        paid[i] += v*K[i][j]
    return min(Fr(t,m*den) for t,m in zip(paid,M))

notcert = []
worst = None
for g,h in hard:
    ratio = dual((g,h))
    if ratio<1:
        notcert.append((g,h,ratio))
    if worst is None or ratio<worst[0]:
        worst = ratio,g,h
print("joint LP certificates",len(hard)-len(notcert),"unresolved",len(notcert),
      "smallest exact certified payment/gain",worst)
print("unresolved classes and certified payment/gain",
      [(g,h,str(q)) for g,h,q in notcert[:40]])

# Independent exact benchmark and the tie accounting from the two
# competing optimum products, by first block, bridge, last block counts.
P = Q = I = 0
for x in range(31):
    for b in range(3):
        for y in range(31):
            wt = C(30,x)*C(2,b)*C(30,y)
            p = x>=21 and b+y<=10
            q = x+b>=22 and y<=9
            P += wt*p
            Q += wt*q
            I += wt*(p and q)
print("30|32 product, 32|30 product, overlap, tie add, tie delete:",P,Q,I,Q-I,P-I)
```
