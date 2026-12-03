```python
from itertools import product, permutations, combinations
from fractions import Fraction
from math import lcm, gcd
from functools import reduce
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components

def signed(A):
    return A - ((A @ A > 0) & (A == 0) & ~np.eye(len(A), dtype=bool))

def system(A):
    n = len(A)
    M = signed(A)
    K = [(d,i) for d in range(n) for i in range(n) if i != d]
    t = n*(n-1)
    B = np.zeros((t+n,t), dtype=int)
    for d in range(n):
        U = [i for i in range(n) if i != d]
        s = slice(d*(n-1),(d+1)*(n-1))
        B[s,s] = signed(A[np.ix_(U,U)]).T
        B[t:,s] = M[U].T
    return K,B

def exact_ray(x):
    q = [Fraction(float(t)).limit_denominator(10**7) for t in x]
    L = lcm(*(t.denominator for t in q))
    a = [int(t*L) for t in q]
    g = reduce(gcd,a)
    assert g and min(a)>=0
    return [t//g for t in a]

def certify(A):
    K,B = system(A)
    S = csr_matrix(B)
    m,n = B.shape
    h = linprog(np.zeros(n), A_ub=S,b_ub=np.zeros(m),
                A_eq=np.ones((1,n)), b_eq=[1],bounds=(0,None),method="highs")
    if h.success:
        z = exact_ray(h.x)
        assert max(B @ np.array(z,dtype=object)) <= 0
        return True
    assert h.status == 2, h.message
    f = linprog(np.ones(m),A_ub=-S.T,b_ub=-np.ones(n),bounds=(0,None),method="highs")
    assert f.success
    w = exact_ray(f.x)
    margins = B.T @ np.array(w,dtype=object)
    assert min(margins)>0
    print("INFEASIBLE; outneighbors =", [list(map(int,np.flatnonzero(row))) for row in A])
    print("full separating weights =",w[len(K):])
    print("deletion separating weights indexed by (deletion, surviving vertex) =",
          {k:t for k,t in zip(K,w) if t})
    print("exact margin range =",min(margins),max(margins))
    M = signed(A)
    g = linprog(np.zeros(len(A)),A_ub=M.T,b_ub=np.zeros(len(A)),
                A_eq=np.ones((1,len(A))),b_eq=[1],bounds=(0,None),method="highs")
    if g.success:
        y = exact_ray(g.x)
        assert max(M.T @ np.array(y,dtype=object)) <= 0
        print("unrestricted full dual =", y)
    return False

def strong(A):
    return connected_components(csr_matrix(A),directed=True,connection="strong",
                                return_labels=False)==1

def search():
    for n in (3,4,5):
        pairs = list(combinations(range(n),2))
        perms = list(permutations(range(n)))
        seen = set()
        successes = 0
        for word in product((0,1,-1),repeat=len(pairs)):
            if word in seen: continue
            T = np.zeros((n,n),dtype=int)
            for (i,j),v in zip(pairs,word): T[i,j],T[j,i]=v,-v
            for p in perms: seen.add(tuple(T[p[i],p[j]] for i,j in pairs))
            A = (T>0).astype(int)
            if strong(A):
                if not certify(A): return
                successes+=1
        print("order",n,"exactly feasible strong isomorphism classes",successes,flush=True)
    rng = np.random.default_rng(20261203)
    stop = monotonic()+115
    counts = {}
    while monotonic()<stop:
        n = int(rng.integers(6,13))
        density = float(rng.choice([.35,.55,.75,.9,1]))
        T = np.triu(rng.choice([-1,0,1],(n,n),p=[density/2,1-density,density/2]),1)
        A = (T-T.T>0).astype(int)
        if not strong(A): continue
        if not certify(A):
            print("preceding random feasible counts",counts)
            return
        counts[n]=counts.get(n,0)+1
    print("additional exactly feasible random samples by order:",counts)
search()
```
