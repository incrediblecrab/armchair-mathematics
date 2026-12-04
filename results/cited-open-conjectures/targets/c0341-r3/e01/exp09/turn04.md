```python
from itertools import product, combinations
from collections import defaultdict
from fractions import Fraction as F
from math import lcm, gcd
from functools import reduce
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# One sector has the path z0-z1-...-z5. Both poles see z0,z5.
# Disk boundary order is (pole,z0,z1,z2,z3,z4,z5).
# A nonempty decoration inserts a hub with independent spoke lengths L.
S = (3,)*7
D = (1,2,3,3,3,3,2)
E = (1,2,1,2,3,3,2)
def rot(L,t):
    return L[t:]+L[:t]
def good(L):
    return not L or all(L[i]+L[j] >=
                        (j-i if (j-i-L[i]-L[j])%2==0 else 7-(j-i))
                        for i,j in combinations(range(7),2))
P = list(product(range(2),repeat=2))
paths = [m for m in product(range(2),repeat=6)
         if not any(a*b for a,b in zip(m,m[1:]))]
def legal(p,m):
    return not (any(p) and (m[0] or m[-1]))
def intern(l,b,h):
    return [v for v in product(range(2),repeat=l-1)
            if not any(a*c for a,c in zip((b,)+v,v+(h,)))]
inside = {(l,b,h):intern(l,b,h) for l in (1,2,3) for b,h in P}

def solve(word,r):
    assert all(good(L) for pair in word for L in pair)
    d = len(word)
    n = r*d
    assert n>=3
    # Rational primal: flow on the closed rim conditioned on the two
    # poles and initial endpoint. The remaining small distributions
    # disintegrate along shared separators. All local masses use the
    # average over rotations by d sectors.
    cols, er, cr = [], {}, {}
    eq, cv = [], []
    def add(cost=0, bal=(), cov=()):
        j = len(cols)
        cols.append(cost)
        for t,a in bal:
            eq.append((er.setdefault(t,len(er)),j,a))
        for t in cov:
            cv.append((cr.setdefault(t,len(cr)),j,-1))
    for p in P:
        bits = [0] if any(p) else [0,1]
        for s in bits:
            for j in range(n):
                for a in ([s] if not j else bits):
                    for b in ([s] if j==n-1 else bits):
                        bal = [(('tile',j%d,p,a,b),-1)]
                        if j:
                            bal.append((('flow',p,s,j,a),-1))
                        if j<n-1:
                            bal.append((('flow',p,s,j+1,b),1))
                        add(int(j==0),bal,[('pole',t) for t in range(2) if j==0 and p[t]])
    for i,pair in enumerate(word):
        for p in P:
            for m in paths:
                if not legal(p,m):
                    continue
                bal = [(('tile',i,p,m[0],m[-1]),r)]
                for t,L in enumerate(pair):
                    if L:
                        bal.append((('disk',i,t,(p[t],)+m),-1))
                add(0,bal,[('z',i,j) for j in range(5) if m[j]])
        for t,L in enumerate(pair):
            if not L:
                continue
            for b in { (p[t],)+m for p in P for m in paths if legal(p,m) }:
                for h in (0,1):
                    if any(not inside[l,b[j],h] for j,l in enumerate(L)):
                        continue
                    bal = [(('disk',i,t,b),1)]
                    bal += [(('sp',i,t,j,b[j],h),-1) for j,l in enumerate(L) if l>1]
                    add(0,bal,[('hub',i,t)] if h else [])
            for j,l in enumerate(L):
                if l==1:
                    continue
                for a,h in P:
                    for mask in inside[l,a,h]:
                        add(0,[(('sp',i,t,j,a,h),1)],
                            [('int',i,t,j,v) for v,c in enumerate(mask) if c])
    def matrix(entries,rows):
        a,b,v = zip(*entries)
        return coo_matrix((v,(a,b)),shape=(rows,len(cols))).tocsr()
    res = linprog(cols,A_eq=matrix(eq,len(er)),b_eq=np.zeros(len(er)),
                  A_ub=matrix(cv,len(cr)),b_ub=-np.ones(len(cr)),bounds=(0,None),
                  method="highs")
    assert res.success,res.message

    # Check every reconstructed primal equality and inequality exactly.
    def primal(cap):
        x = [F(float(z)).limit_denominator(cap) for z in res.x]
        e = [0]*len(er)
        c = [0]*len(cr)
        for i,j,a in eq:
            e[i] += a*x[j]
        for i,j,a in cv:
            c[i] += a*x[j]
        if min(x)>=0 and not any(e) and max(c)<=-1:
            return sum(x[j] for j,a in enumerate(cols) if a)
    upper = primal(100000)
    if upper is None:
        upper = primal(100000000)

    # Convert the coverage dual to exact integer vertex weights, not
    # solver feasibility flags. Independently recompute MWIS by max-plus
    # transfer: a shared six-bit path is chosen ONCE for the two disks.
    dual = -res.ineqlin.marginals
    weights = {u:F(max(0,float(dual[j]))).limit_denominator(100000) /
               (1 if u[0]=='pole' else r) for u,j in cr.items()}
    mult = lcm(*(x.denominator for x in weights.values()))
    w = {u:int(x*mult) for u,x in weights.items()}
    g = reduce(gcd,w.values())
    w = {u:a//g for u,a in w.items()}
    W = sum(a*(1 if u[0]=='pole' else r) for u,a in w.items())
    A = 0
    for p in P:
        tr = []
        for i,pair in enumerate(word):
            M = {}
            for m in paths:
                if not legal(p,m):
                    continue
                v = sum(w['z',i,j] for j in range(5) if m[j])
                for t,L in enumerate(pair):
                    if not L:
                        continue
                    b = (p[t],)+m
                    hz = []
                    for h in (0,1):
                        z = h*w['hub',i,t]
                        for j,l in enumerate(L):
                            masks = inside[l,b[j],h]
                            if not masks:
                                break
                            z += max(sum(w['int',i,t,j,s] for s,a in enumerate(mask) if a)
                                     for mask in masks)
                        else:
                            hz.append(z)
                    v += max(hz)
                k = m[0],m[-1]
                M[k] = max(M.get(k,0),v)
            tr.append(M)
        for s in (0,1):
            dp = {s:0}
            for j in range(n):
                nd = {}
                for (a,b),v in tr[j%d].items():
                    if a in dp:
                        nd[b] = max(nd.get(b,0),v+dp[a])
                dp = nd
            if s in dp:
                A = max(A,dp[s]+sum(w['pole',t] for t in (0,1) if p[t]))
    lower = F(W,A)
    assert upper is None or lower<=upper
    return lower,upper,W,A

start = monotonic()
words = [
    ('plain',[((),())]), ('S/-',[(S,())]), ('S/S',[(S,S)]),
    ('D/D',[(D,D)]), ('D/D+3',[(D,rot(D,3))]),
    ('E/E+3',[(E,rot(E,3))]), ('S/E',[(S,E)]),
    ('alternating',[(S,rot(E,2)),(rot(D,5),S)]),
    ('three',[(S,rot(E,2)),(rot(D,5),S),(E,rot(E,3))])]
best = F(0)
for name,word in words:
    for r in ([3,4,5,7,12] if len(word)==1 else [2,3,5,8]):
        lo,hi,W,A = solve(word,r)
        print(name,"repeat",r,"W,A",W,A,"lower",str(lo),"upper",str(hi),
              "2W-5A",2*W-5*A,flush=True)
        if lo>best:
            best=lo
            champ=name,r,W,A
    if monotonic()-start>235:
        break
print("highest certified lower bound",best,champ,"seconds",round(monotonic()-start,1))
```
