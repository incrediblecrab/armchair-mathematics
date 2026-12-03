```python
from fractions import Fraction
from itertools import combinations
from math import comb, factorial

def sd(lam):
    return {(i, j) for i, a in enumerate(lam, 1) for j in range(i, i+a)}

def leq(a, b):
    return len(a) <= len(b) and all(x <= y for x, y in zip(a, b))

def core_certificate(lam, mu):
    w = lam[0]
    d = sum(lam) - sum(mu)
    states = [p for k in range(w+1)
              for p in combinations(range(w, 0, -1), k)
              if leq(mu, p) and leq(p, lam)]
    low = [p for p in states if not p or p[0] < w]
    high = [p for p in states if p and p[0] == w]

    def chains(group, start, reverse):
        pred = {p: [q for q in group if p != q and
                    (leq(p, q) if reverse else leq(q, p))] for p in group}
        layers = [{p: int(p == start) for p in group}]
        for _ in range(d-1):
            old = layers[-1]
            layers.append({p: sum(old[q] for q in pred[p]) for p in group})
        return layers

    before = chains(low, mu, False)
    after = chains(high, lam, True)
    cross = [(p,q) for p in low for q in high if leq(p,q)]
    h = {}
    for a in range(d):
        across = {q: 0 for q in high}
        for p,q in cross:
            across[q] += before[a][p]
        for b in range(d-a):
            v = sum(across[q]*after[b][q] for q in high)
            if v:
                h[a,b] = v

    # Fixed x=s+1, formally at t=0: binom(-s-1,b)=(-1)^b binom(s+b,b).
    g = [sum(v * (-1)**b * comb(s,a) * comb(s+b,b)
             for (a,b),v in h.items()) for s in range(d+1)]
    q = []
    for k in range(d):
        q.append((-1)**k * g[0])
        g = [y-x for x,y in zip(g,g[1:])]
    assert g == [0]
    A = tuple(sum(comb(d-1-k,r-k)*q[k] for k in range(r+1)) for r in range(d))
    return h, A

def beta_value(A,E,N):
    n = len(A)-1
    return Fraction(sum(c*factorial(N+r)*factorial(E+n-r) for r,c in enumerate(A)),
                    factorial(E+N+n+1))

def vandermonde(h,E,N):
    m = E+N
    return sum(Fraction(v*(-1)**(a+j)*comb(N,b-j)*comb(m+j,j)
                        *factorial(E)*factorial(N+j+a), factorial(m+j+a+1))
               for (a,b),v in h.items() for j in range(b+1))

def extension(lam,mu,E,N):
    w = lam[0]
    L = tuple(range(w+E+N, w+E-1, -1)) + lam[1:]
    M = tuple(range(w+E+N-1, w+E-1, -1)) + mu
    assert leq(M,L) and all(a>b for p in (M,L) for a,b in zip(p,p[1:]))
    shape = {(i+N,j+N) for i,j in sd(lam)-sd(mu)}
    shape.update((N+1,w+N+k) for k in range(1,E+1))
    shape.update((N+1-k,w+N+E) for k in range(1,N+1))
    assert shape == sd(L)-sd(M)
    return L,M

def strict_chain_sum(L,M):
    cells = sorted(sd(L)-sd(M))
    bits = {p: 1<<k for k,p in enumerate(cells)}
    needed = [bits.get((i-1,j),0) | bits.get((i,j-1),0) for i,j in cells]
    d = len(cells)
    ideals, ids = [0], {0:0}
    edges = [[] for _ in cells]
    for u,I in enumerate(ideals):
        for k,r in enumerate(needed):
            bit = 1<<k
            if I&bit or I&r != r:
                continue
            J = I|bit
            if J not in ids:
                ids[J] = len(ideals)
                ideals.append(J)
            edges[k].append((u,ids[J]))
    full = ids[(1<<d)-1]
    f = [int(I == 0) for I in ideals]
    C = []
    for _ in range(d):
        z = f.copy()
        # Each nested pair of ideals has exactly one path adding the difference
        # in row-major order. Subtract the empty path to enforce strictness.
        for batch in edges:
            for u,v in batch:
                z[v] += z[u]
        f = [y-x for x,y in zip(f,z)]
        C.append(f[full])
    return C, sum(Fraction((-1)**k*v,k+1) for k,v in enumerate(C))

staircases = [(tuple(range(w,0,-1)), ()) for w in range(1,8)]
skews = [((3,2,1),(1,)), ((4,3,1),(2,)), ((6,5,3,2,1),(3,1)),
         ((7,6,4,3,2),(4,2)), ((7,6,5,3,2,1),(5,3,1))]
pairs = ((1,0),(1,3),(3,1),(3,3),(2,5))
checks = 0
for lam,mu in staircases + skews:
    h,A = core_certificate(lam,mu)
    assert min(A) >= 0 and max(A) > 0
    if not mu:
        w,n = lam[0],len(A)-1
        k = w-1
        assert A == tuple(2**k*comb(n-2*k,r-k) if k <= r <= n-k else 0
                          for r in range(n+1))
    for E,N in pairs:
        L,M = extension(lam,mu,E,N)
        C,actual = strict_chain_sum(L,M)
        assert actual == beta_value(A,E,N) == vandermonde(h,E,N)
        checks += 1
        if (lam,mu) == ((4,3,1),(2,)) and (E,N) in ((1,3),(3,1),(3,3)):
            print("SKEW EXAMPLE", "A", A, "E,N", (E,N), "lambda,mu", (L,M),
                  "linear", actual, "C", C)
    if lam == staircases[-1][0]:
        exact = Fraction(64*factorial(106)**2, factorial(213))
        assert beta_value(A,100,100) == exact
        print("WIDTH-7 STAIRCASE, (100,100)", exact)
print("Independent three-way exact agreements:", checks, "over", len(staircases+skews), "cores.")
```
