```python
from itertools import product, permutations
from collections import Counter
from fractions import Fraction as Q
from math import comb, factorial, prod, sqrt
from functools import lru_cache
import time
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import lil_matrix, csr_matrix, hstack, vstack, eye

# A table on the selectors chooses either a constant sign or a signed
# balanced payload. Odd lifting adds the mean without increasing an odd cap.
A = {1: Q(1), 3: Q(3,2), 5: Q(17,8)}
start = time.monotonic()

def K(n,j,s):
    return sum((-1)**i * comb(s,i) * comb(n-s,j-i)
               for i in range(max(0,j-n+s),min(j,s)+1))

# First see where even the fractional shell tables have room to win.
# The dual coefficients give rational certificates independently of HiGHS.
def shell(n,d,arms,bonus):
    caps = [d]+[d-k for k in arms]
    basis = [(a,j) for a,r in enumerate(caps) for j in range(r+1,n+1)]
    signs = [[n-2*s+bonus for s in range(n+1)]] + [[A[k]]*(n+1) for k in arms]
    H, rhs = [], []
    for a in range(len(caps)):
        for s in range(n+1):
            for e in (-1,1):
                row = [0.]*(n+1)
                row[s] = -1.
                H.append(row + [(-e*K(n,j,s)/comb(n,j) if b==a else 0.)
                                for b,j in basis])
                rhs.append(-e*float(signs[a][s]))
    c = [comb(n,s)/2**n for s in range(n+1)]+[0]*len(basis)
    sol = linprog(c,A_ub=H,b_ub=rhs,bounds=(None,None),method="highs")
    assert sol.success
    coeff = {(b,j):Q(float(z)/comb(n,j)).limit_denominator(10**7)
             for (b,j),z in zip(basis,sol.x[n+1:])}
    rho = [max(abs(Q(signs[a][s])-sum(coeff[a,j]*K(n,j,s)
                    for j in range(r+1,n+1))) for a,r in enumerate(caps))
           for s in range(n+1)]
    bound = sum(comb(n,s)*z for s,z in enumerate(rho))/2**n
    return bound, {ij:str(x) for ij,x in coeff.items() if x}

for d,arms in [(7,(5,)),(9,(5,)),(9,(1,3,5))]:
    for bonus in (0,1):
        passed = []
        for n in range(d,min(2*d+7,27)):
            bound,cd = shell(n,d,arms,bonus)
            if bound**2 > d:
                print("first shell opening",d,arms,"mean bonus",bonus,n,float(bound))
                break
            passed.append((n,bound,cd))
        if passed:
            n,u,cd = passed[-1]
            print("last exact upper",d,arms,bonus,n,str(u),cd)
        if d==9 and arms==(5,) and bonus==0:
            print("eleven selector dual",shell(11,d,arms,bonus))
print("shell time",round(time.monotonic()-start,1),flush=True)

# Search actual Boolean tables. A group (s,b) means b exchangeable
# blocks of s exchangeable bits; different groups remain distinguished.
def run(groups,d,arms,secs):
    sizes = tuple(s for s,b in groups for _ in range(b))
    n = sum(sizes)
    slices,off = [],0
    for s,b in groups:
        slices.append(slice(off,off+b))
        off += b
    def canon(w):
        return tuple(j for sl in slices for j in sorted(w[sl]))
    from itertools import combinations_with_replacement
    orbits = [sum(t,()) for t in product(*[
        list(combinations_with_replacement(range(s+1),b)) for s,b in groups])]
    index = {x:i for i,x in enumerate(orbits)}
    N = len(orbits)
    if N*(1+2*len(arms))>1700:
        return "large"
    mass = []
    for x in orbits:
        m = prod(comb(s,j) for s,j in zip(sizes,x))
        for sl in slices:
            m *= factorial(len(x[sl]))//prod(factorial(k) for k in Counter(x[sl]).values())
        mass.append(m)
    assert sum(mass)==2**n
    @lru_cache(None)
    def diffs(r):
        rows = []
        for reverse in [False,True]:
            for w in orbits:
                if sum(w)<=r:
                    continue
                # One (r+1)-face per high orbit suffices by triangularity:
                # a degree-r interpolant agreeing below this weight agrees at w.
                h,rem = [0]*len(w),r+1
                for i in sorted(range(len(w)),key=lambda i:-w[i]):
                    h[i] = min(rem,w[i]); rem-=h[i]
                row = Counter()
                for e in product(*(range(v+1) for v in h)):
                    x = tuple(t-j for t,j in zip(w,e))
                    if reverse:
                        x=tuple(s-j for s,j in zip(sizes,x))
                    row[index[canon(x)]] += (-1)**sum(e)*prod(comb(v,j) for v,j in zip(h,e))
                rows.append(row)
        D = lil_matrix((len(rows),N))
        for i,row in enumerate(rows):
            for j,u in row.items():
                D[i,j]=u
        return D.tocsr()
    # v = 1 - 2*z - sum(h+ + h-); require the indicators disjoint.
    I = eye(N,format="csr")
    p = 1+2*len(arms)
    D = diffs(d)
    eq = [hstack([2*D]+[D]*(p-1))]
    for a,k in enumerate(arms):
        D = diffs(d-k)
        grid = [csr_matrix(D.shape) for _ in range(p)]
        grid[1+2*a],grid[2+2*a] = D,-D
        eq.append(hstack(grid))
    D = vstack(eq).tocsr()
    t = np.array([1+n-2*sum(w) for w in orbits])
    pm = np.array(mass)/2**n
    obj = np.concatenate([-2*t*pm]+[
        (e*float(A[k])-t)*pm for k in arms for e in (1,-1)])
    const = float(t@pm)
    assert abs(const-1)<1e-8
    mat = vstack([D,hstack([I]*p),csr_matrix(obj[None,:])],format='csr')
    U = np.r_[np.zeros(D.shape[0]),np.ones(N),np.inf]
    L = np.r_[np.zeros(D.shape[0]),np.full(N,-np.inf),sqrt(d)-const+1e-9]
    res = milp(-obj,integrality=np.ones(N*p),
               bounds=Bounds(0,1),constraints=LinearConstraint(mat,L,U),
               options={'time_limit':secs,'mip_rel_gap':0})
    if res.x is None:
        return ("infeasible" if res.status==2 else "timeout")
    X = np.rint(res.x).astype(int).reshape(p,N)
    v = 1-2*X[0]-X[1:].sum(axis=0)
    hs = [X[1+2*a]-X[2+2*a] for a in range(len(arms))]
    if not all(abs(v[i])+sum(abs(h[i]) for h in hs)==1 for i in range(N)):
        return "bad rounding"
    # Independent exact verification at the all-zero corner of every order.
    def check(f,r):
        for w in orbits:
            if sum(w)<=r: continue
            c = sum((-1)**(sum(w)-sum(e))*prod(comb(t,j) for t,j in zip(w,e))*
                    int(f[index[canon(e)]]) for e in product(*(range(t+1) for t in w)))
            if c: return False
        return True
    gain = sum(Q(m,2**n)*(int(y)*int(tt)+sum(A[k]*int(h[i]) for k,h in zip(arms,hs)))
               for i,(m,y,tt) in enumerate(zip(mass,v,t)))
    if gain>0 and gain**2>d and check(v,d) and all(check(h,d-k) for k,h in zip(arms,hs)):
        print("EXACT STRICT SEED",groups,d,arms,gain,
              "cells",orbits,"terminal",list(v),"routers",[list(h) for h in hs],flush=True)
        return "WIN"
    return "nonwitness"

cases = [
    ((2,8),), ((3,5),), ((4,4),), ((3,6),), ((2,9),),
    ((1,1),(3,5)), ((2,1),(3,5)), ((1,1),(4,4)), ((2,1),(4,4)),
    ((3,3),(2,4)), ((3,4),(2,2)), ((3,3),(4,2)), ((4,3),(2,3)),
    ((3,7),), ((4,5),), ((2,11),), ((1,1),(3,6)), ((1,1),(4,5)),
    ((3,8),), ((4,6),), ((5,4),), ((5,5),), ((6,4),),
    ((2,6),(3,2)), ((2,3),(4,3)), ((3,3),(5,2)), ((5,3),(3,2)),
    ((3,6),(1,2)), ((4,5),(1,2)), ((4,7),), ((5,6),),
]
jobs = [(g,d,arms) for arms in [(),(5,),(3,5)] for d in [7,9,11] for g in cases
        if sum(s*b for s,b in g)>= (d+3 if arms else (2*d+1))]
# Interleave search families, avoiding all the budget going to one cap.
import random
random.Random(7109).shuffle(jobs)
summary = Counter()
for g,d,arms in jobs:
    if time.monotonic()-start>280: break
    ans=run(g,d,arms,2.0)
    summary[d,arms,ans]+=1
    if ans=="WIN": break
print("solver outcomes (not Lean exclusions)",dict(summary),flush=True)
```
