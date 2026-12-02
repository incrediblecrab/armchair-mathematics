```python
from math import comb, lcm
from fractions import Fraction
from itertools import combinations
from functools import cache
from random import Random
from time import monotonic

start = monotonic()
D = lcm(*range(1, 46))  # covers all width-9 chain lengths and all path-entry degrees below

def parts(w):
    return [tuple(b for b in range(w, 0, -1) if s & (1 << (b-1)))
            for s in range(1 << w)]

def inside(a, b):
    return len(a) <= len(b) and all(x <= y for x, y in zip(a, b))

def lattice(w):
    P = parts(w)
    edges = []
    for dst, L in enumerate(P):
        for i, b in enumerate(L):
            if i+1 < len(L) and L[i+1] == b-1:
                continue
            src = dst ^ (1 << (b-1))
            if b > 1:
                src ^= 1 << (b-2)
            edges.append((i, i+b, src, dst))
    # Every inclusion has exactly one route adding its cells in row-major order.
    return P, [(src, dst) for _, _, src, dst in sorted(edges)]

def zeta(v, edges):
    u = v.copy()
    for a, b in edges:
        u[b] += u[a]
    return u

@cache
def weights(d):
    # If F(N+1)-F(N)=g(N) and deg F <= d, these are the
    # weights of g(r+s) in D*F'(r), by Lagrange interpolation.
    out = [0]*d
    u = 0
    for j in range(d, 0, -1):
        u += (-1)**(j-1) * comb(d, j) * (D//j)
        out[j-1] = u
    return tuple(out)

@cache
def single(W, ell, r):
    return sum(c*comb(r+s+W-ell, W-1) for s, c in enumerate(weights(W)))

@cache
def pair(W, ell, r, i, b):
    # Q(N) sums over N > z > w >= 0: ascending h means descending z.
    # Its forward difference is f1(z)*sum_{w<z}fi(w) - fi(z)*sum_{w<z}f1(w).
    ans = 0
    for s, c in enumerate(weights(W+b)):
        A = r+s+W-ell
        B = r+s+b-1-ell+i
        ans += c*(comb(A, W-1)*comb(B, b) - comb(B, b-1)*comb(A, W))
    return ans

@cache
def pair_column(L, p):
    ell = len(L)
    return (0,) + tuple(pair(L[0], ell, ell-p-1, i, L[i-1])
                        for i in range(2, ell+1))

def linear(L, M):
    # D times the Pfaffian derivative, for a connected shape with no empty rows.
    W, ell, p = L[0], len(L), len(M)
    m = ell-p
    if m == 0:
        k = W-M[-1]
        den = k*comb(k-1, ell-1)
        assert D % den == 0
        return D//den
    r = m-1
    total = single(W, ell, r) if m % 2 else 0
    if r:
        v = list(pair_column(L, p))
        # Fixed columns followed by r old free columns are unit lower
        # triangular after deleting the first row. Solve for pair cofactors.
        for j, mu in enumerate(M):
            q = v[j+1]
            for i in range(j+2, ell):
                dx, dy = L[i]-mu, i-j-1
                if dx >= 0:
                    v[i] -= q*comb(dx+dy, dy)
        for a in range(r):
            j = p+1+a
            q = v[j]
            total += (-1)**a*q
            for i in range(j+1, ell):
                v[i] -= q*comb(L[i]-1+i-j, i-j)
    return (-1)**p*total

def classify(L, M):
    mu = M + (0,)*(len(L)-len(M))
    rows = [i for i, b in enumerate(L) if b != mu[i]]
    if not rows:
        return "empty", 0
    a, b = rows[0], rows[-1]
    if b-a+1 != len(rows) or any(mu[i] > L[i+1] for i in range(a, b)):
        return "disconnected", 0
    return "connected", linear(L[a:b+1], M[a:b+1])

def determinant(A):
    sign = prev = 1
    for j in range(len(A)-1):
        k = next((k for k in range(j, len(A)) if A[k][j]), None)
        if k is None:
            return 0
        if k != j:
            A[k], A[j] = A[j], A[k]
            sign = -sign
        pivot = A[j][j]
        for i in range(j+1, len(A)):
            for h in range(j+1, len(A)):
                A[i][h] = (A[i][h]*pivot-A[i][j]*A[j][h])//prev
        prev = pivot
    return sign*A[-1][-1]

def unsummed(L, M, t):
    ell, p = len(L), len(M)
    fixed = [(u-1, j) for j, u in enumerate(M, 1)]
    def paths(dx, dy):
        return comb(dx+dy, dx) if min(dx, dy) >= 0 else 0
    return sum(determinant([[paths(b-1-x, t+i-1-y) for x, y in
                             fixed+[(0, h) for h in H]]
                            for i, b in enumerate(L, 1)])
               for H in combinations(range(p+1, t+ell), ell-p))

def mask(L):
    return sum(1 << (b-1) for b in L)

P, edges = lattice(9)
probes = [(tuple(range(9, 0, -1)), ()), ((7, 5, 2, 1), (3, 1)),
          ((9, 8, 6, 4, 3, 1), (7, 4)), ((9, 7, 6, 4, 2), (6, 3))]
for L, M in probes:
    v = [0]*len(P)
    v[mask(M)] = 1
    for t in (1, 2, 3):
        v = zeta(v, edges)
        assert unsummed(L, M, t) == v[mask(L)], (L, M, t)
print("12 unsummed determinant counts agree with shifted-ideal multichains.", flush=True)

counts = dict(empty=0, disconnected=0, connected=0)
best = None
for src, M in enumerate(P):
    v = [0]*len(P)
    v[src] = 1
    logrow = [0]*len(P)
    for j in range(1, 46-sum(M)):
        u = zeta(v, edges)
        v = [a-b for a, b in zip(u, v)]
        factor = (-1)**(j-1)*(D//j)
        for k, c in enumerate(v):
            if c:
                logrow[k] += factor*c
    for k, L in enumerate(P):
        if not inside(M, L):
            continue
        kind, val = classify(L, M)
        assert val == logrow[k], (L, M, Fraction(val,D), Fraction(logrow[k],D))
        counts[kind] += 1
        if kind == "connected" and (best is None or val < best[0]):
            best = val, L, M
assert counts == dict(empty=512, disconnected=29636, connected=62230)
assert Fraction(best[0], D) == Fraction(128,109395)
print("All width<=9 derivatives independently matched:", counts,
      "min", Fraction(best[0],D), best[1:], "elapsed", round(monotonic()-start,1), flush=True)

def jagged(a):
    return any(x-y > 1 for x, y in zip(a,a[1:]))

def inners(L, p, a=()):
    j = len(a)
    if j == p:
        yield a
    else:
        hi = min(L[j+1], a[-1]-1) if a else L[1]
        for b in range(p-j, hi+1):
            yield from inners(L, p, a+(b,))

def exhaustive(w):
    for L in parts(w):
        if len(L) < 4 or L[0] != w or not jagged(L):
            continue
        for p in range(2, len(L)-1):
            for M in inners(L, p):
                if jagged(M):
                    yield L, M

def samples(w):
    rng = Random(710000+w)
    seen = set()
    for _ in range(1600):  # bounded proposals, no retry loop
        ell = rng.randint(4, w-1)
        L = (w,)+tuple(sorted(rng.sample(range(1,w), ell-1), reverse=True))
        p = rng.randint(2, ell-2)
        a = []
        for j in range(p):
            hi = min(L[j+1], a[-1]-1) if a else L[1]
            a.append(rng.randint(p-j, hi))
        M = tuple(a)
        if jagged(L) and jagged(M) and (L,M) not in seen:
            seen.add((L,M))
            yield L,M

def certify(L, M):
    # Independent strict-chain certificate, restricted to this interval.
    P, E = lattice(L[0])
    ids = {i:j for j,i in enumerate(i for i,x in enumerate(P)
                                      if inside(M,x) and inside(x,L))}
    E = [(ids[a],ids[b]) for a,b in E if a in ids and b in ids]
    v = [0]*len(ids)
    v[ids[mask(M)]] = 1
    cs = []
    for j in range(1, sum(L)-sum(M)+1):
        u = zeta(v,E)
        v = [a-b for a,b in zip(u,v)]
        cs.append(v[ids[mask(L)]])
    return cs, sum(Fraction((-1)**(j-1)*c,j) for j,c in enumerate(cs,1))

for w in (10,11,12,14,16):
    mode = "exhaustive" if w <= 11 else "sample"
    best = None
    zeros = n = 0
    ms = {}
    for L,M in (exhaustive(w) if w <= 11 else samples(w)):
        val = linear(L,M)
        n += 1
        zeros += val == 0
        m = len(L)-len(M)
        ms[m] = ms.get(m, 0)+1
        if best is None or val < best[0]:
            best = val,L,M
        if val < 0:
            print("Candidate", L,M,Fraction(val,D),flush=True)
            cs, exact = certify(L,M)
            assert exact == Fraction(val,D)
            print("CERTIFIED", L,M,exact,"strict chain counts",cs,flush=True)
            break
    print(mode, "width",w,"tested",n,"zeros",zeros,"by m",ms,
          "minimum",Fraction(best[0],D),"at",best[1:],
          "elapsed",round(monotonic()-start,1),flush=True)
    if best[0] < 0:
        break
```
