```python
from itertools import permutations, combinations
from fractions import Fraction
from math import lcm, gcd
from functools import reduce
from time import monotonic
from collections import Counter
import numpy as np
from scipy.optimize import linprog

rng = np.random.default_rng(20261203)
end = monotonic() + 260

def signed(A):
    return A - ((A @ A > 0) & (A == 0) & ~np.eye(len(A), dtype=bool))

def system(A):
    n = len(A)
    M = signed(A)
    m = n*(n-1)
    B = np.zeros((m+n,m), dtype=int)
    for d in range(n):
        U = np.r_[0:d,d+1:n]
        s = slice(d*(n-1),(d+1)*(n-1))
        B[s,s] = signed(A[np.ix_(U,U)]).T
        B[m:,s] = M[U].T
    return B

def integer_feasible(B,x):
    for cutoff,den in [(1e-8,10000),(1e-10,10**6),(1e-12,10**9)]:
        q = [Fraction(float(t)).limit_denominator(den) if t>cutoff else Fraction(0)
             for t in x]
        L = lcm(*(v.denominator for v in q))
        z = [int(v*L) for v in q]
        if max(z) and max(B @ np.array(z,dtype=object)) <= 0:
            return z

def strong(A):
    reach = A.astype(bool)
    for i in range(len(A)):
        reach |= reach[:,i,None] & reach[None,i,:]
    return reach.all()

def certify(A):
    B = system(A)
    m,n = B.shape
    for attempt in range(3):
        c = np.zeros(n) if attempt == 0 else rng.integers(0,100,n)
        opts = dict(time_limit=3, primal_feasibility_tolerance=1e-9,
                    dual_feasibility_tolerance=1e-9)
        h = linprog(c,A_ub=B,b_ub=np.zeros(m),A_eq=np.ones((1,n)),b_eq=[1],
                    bounds=(0,None),method="highs-ds",options=opts)
        if h.success and integer_feasible(B,h.x) is not None:
            return "feasible"
        if h.status == 2 or attempt == 2:
            f = linprog(np.ones(m),A_ub=-B.T,b_ub=-np.ones(n),bounds=(0,None),
                        method="highs",options=opts)
            if f.success:
                w = np.array([max(0,round(float(x)*10**6)) for x in f.x],dtype=object)
                g = reduce(gcd,w)
                if g and min(B.T @ w)>0:
                    w = w//g
                    print("INFEASIBLE outneighbors:",[np.flatnonzero(row).tolist() for row in A])
                    print("integer separator (deletion blocks, then full):",w.tolist())
                    print("exact margin range:",min(B.T@w),max(B.T@w))
                    M = signed(A)
                    h = linprog(np.zeros(len(A)),A_ub=M.T,b_ub=np.zeros(len(A)),
                                A_eq=np.ones((1,len(A))),b_eq=[1],bounds=(0,None))
                    if h.success:
                        print("verified unrestricted full dual:",integer_feasible(M.T,h.x))
                    return "infeasible"
    return "unresolved"

def representatives(n):
    pairs = list(combinations(range(n),2))
    k = len(pairs)
    pow3 = 3**np.arange(k)
    index = {p:t for t,p in enumerate(pairs)}
    perms = list(permutations(range(n)))
    C = np.zeros((len(perms),k),dtype=int)
    for a,p in enumerate(perms):
        for t,(i,j) in enumerate(pairs):
            u,v = p[i],p[j]
            C[a,index[min(u,v),max(u,v)]] = pow3[t] if u<v else -pow3[t]
    size = 3**k
    seen = np.zeros(size,dtype=bool)
    I,J = np.array(pairs).T
    for start in range(0,size,65536):
        for c in np.flatnonzero(~seen[start:start+65536])+start:
            if seen[c]: continue
            trits = c//pow3 % 3 - 1
            seen[size//2 + C @ trits] = True
            T = np.zeros((n,n),dtype=int)
            T[I,J],T[J,I] = trits,-trits
            yield (T>0).astype(int)

def run():
    counts = Counter()
    reps = 0
    for A in representatives(6):
        reps += 1
        if strong(A):
            outcome = certify(A)
            counts[outcome] += 1
            if outcome == "infeasible": return
        if monotonic()>end:
            print("partial order-six enumeration:",reps,counts)
            return
    print("order 6, all isomorphism classes:",reps,"strong:",dict(counts),flush=True)
    stats = Counter()
    while monotonic()<end:
        n = int(rng.integers(7,14))
        density = float(rng.choice([.35,.55,.75,.9,1]))
        T = np.triu(rng.choice([-1,0,1],(n,n),p=[density/2,1-density,density/2]),1)
        if rng.random()<.4:
            offsets = rng.choice([-1,0,1],size=(n-1)//2)
            for i,j in combinations(range(n),2):
                k = (j-i)%n
                if k!=n-k and rng.random()<.85:
                    T[i,j] = offsets[min(k,n-k)-1]*(1 if k<n-k else -1)
        A = (T-T.T>0).astype(int)
        if not strong(A): continue
        outcome = certify(A)
        stats[n,outcome] += 1
        if outcome == "infeasible": break
    print("random strong samples by (order,result):",dict(sorted(stats.items())))
run()
```
