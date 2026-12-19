```python
from itertools import combinations
from collections import Counter, deque
from math import comb, prod
import numpy as np
import sympy as sp

X, g, x = 6, 9, 10
BX, BG, Bx = 1 << X, 1 << g, 1 << x
labels = "ABCDEFXYZgx"

def mask(I):
    return sum(1 << i for i in I)

def parity(I):
    return (-1) ** sum(a > b for a, b in combinations(I, 2))

class Chi:
    def __init__(self, E, r, f):
        self.E, self.r = tuple(E), r
        self.tab = {I: f(I) for I in combinations(self.E, r)}
        self.bases = [mask(I) for I, s in self.tab.items() if s]

    def __call__(self, I):
        if len(set(I)) != self.r:
            return 0
        return parity(I) * self.tab[tuple(sorted(I))]

    def rank(self, S):
        return max((S & B).bit_count() for B in self.bases)

def dual(D):
    def f(I):
        J = tuple(j for j in D.E if j not in I)
        return parity(I + J) * D.tab[J]
    return Chi(D.E, len(D.E) - D.r, f)

def lex(D, k, seq):
    assert k > max(D.E)
    def f(I):
        if k not in I:
            return D.tab[I]
        return next((s for j in seq if (s := D(I[:-1] + (j,)))), 0)
    return Chi(D.E + (k,), D.r, f)

def contract(D, k):
    return Chi([i for i in D.E if i != k], D.r - 1, lambda I: D((k,) + I))

pts = [(0,0,1), (1,0,1), (3,0,1), (0,1,1), (2,1,1), (7,1,1),
       (2,1,3), (21,3,10), (19,2,7)]
def resolved(I):
    (a,b,c), (d,e,f), (h,i,j) = [pts[k] for k in I]
    v = a*(e*j-f*i) - b*(d*j-f*h) + c*(d*i-e*h)
    if I == (6,7,8):
        assert v == 0
        return 1
    return (v > 0) - (v < 0)

P = Chi(range(9), 3, resolved)
for I in combinations(P.E, 2):
    for J in combinations(P.E, 4):
        signs = {(-1)**k * P(I + (j,)) * P(J[:k] + J[k+1:])
                 for k, j in enumerate(J)} - {0}
        assert len(signs) != 1
print("P zero triples:", ["".join(labels[j] for j in I) for I,v in P.tab.items() if not v])
A = dual(lex(dual(P), g, P.E))
section = contract(A, X)
Ap = lex(A, x, (X, g))

def below(face, other):
    p,n = face
    q,m = other
    return not ((p & ~q) | (n & ~m))

def enumerate_affine(D):
    allbits = mask(D.E)
    coc = set()
    for I in combinations(D.E, D.r - 1):
        s = [(j, D(I + (j,))) for j in D.E]
        p, n = mask(j for j,v in s if v > 0), mask(j for j,v in s if v < 0)
        if p | n:
            coc.update(((p,n), (n,p)))
    faces = {(0,0)}
    queue = deque(faces)
    while queue:
        p,n = queue.popleft()
        for u,v in coc:
            if (p & v) or (n & u):
                continue
            h = (p | u, n | v)
            if h not in faces:
                faces.add(h)
                queue.append(h)
    inf = {(p,n) for p,n in faces if (p | n) and not ((p | n) & BG)}
    finite = {(p,n) for p,n in faces if p & BG}
    zeros = {allbits ^ (p | n) for p,n in finite}
    assert all(D.rank(z) == z.bit_count() for z in zeros)
    F = {p for p,n in finite if (p | n) == allbits}
    U = {p for p in F if any(below(h, (p, allbits ^ p)) for h in inf)}
    return F,U,finite,inf

F,U,_,inf = enumerate_affine(A)
C,CU,_,cinf = enumerate_affine(section)
Fp,Up,facesp,infp = enumerate_affine(Ap)
print("counts (feasible, unbounded, bounded, nonzero infinity faces):",
      [(len(f),len(u),len(f-u),len(h)) for f,u,h in [(F,U,inf),(C,CU,cinf),(Fp,Up,infp)]])

def outer(t):
    return t | (Bx if t & BX else 0)

assert infp == {(outer(p),outer(n)) for p,n in inf}
assert cinf == {(p,n) for p,n in inf if not ((p | n) & BX)}
assert Fp == {outer(t) for t in F} | {t | Bx for t in C}
assert Up == {outer(t) for t in U} | {t | Bx for t in CU}
assert all(t in F and (t | BX) in F for t in C)
assert all(t in U and (t | BX) in U for t in CU)
print("strip counts by (strip unbounded, number of unbounded outer neighbors):",
      sorted(Counter((t in CU, int(t in U) + int((t | BX) in U)) for t in C).items()))

# All remaining coordinates give the same separation monomial in the three
# vectors of a fiber. This local congruence thus checks every multivariate entry.
a,b = sp.symbols("a b")
den = 1-a*a*b*b
alpha,delta = b*(1-a*a)/den, a*(1-b*b)/den
gamma = (1-a*a)*(1-b*b)/den
local = sp.Matrix([[1,a*b,b],[a*b,1,a],[b,a,1]])
L = sp.eye(3)
L[2,0],L[2,1] = -alpha,-delta
expected = sp.Matrix([[1,a*b,0],[a*b,1,0],[0,0,gamma]])
assert all(sp.cancel(v) == 0 for v in L*local*L.T - expected)
print("symbolic projection OK; gamma exponents (full, unbounded, quotient):",
      len(C),len(CU),len(CU)-len(C))

def detmod(M,p):
    M = np.array(M, dtype=np.int64, copy=True) % p
    n = len(M)
    d = 1
    for i in range(n):
        if not M[i,i]:
            k = next((k for k in range(i+1,n) if M[k,i]), None)
            if k is None:
                return 0
            M[[i,k]] = M[[k,i]]
            d = -d
        v = int(M[i,i])
        d = d*v % p
        if i+1 < n:
            f = M[i+1:,i] * pow(v,-1,p) % p
            M[i+1:,i+1:] = (M[i+1:,i+1:] - f[:,None]*M[i,i+1:]) % p
    return d

# Direct check of the raw V determinants, with independent X and x weights.
p0 = 1000000007
weights = [2,3,5,7,11,13,17,19,23,1,29]
merged = weights.copy()
merged[X] *= weights[x]
def rawR(f,u,w):
    mon = [prod(w[j] for j in range(len(w)) if s >> j & 1) % p0 for s in range(1 << len(w))]
    def detV(T):
        T = sorted(T)
        return detmod([[mon[s^t] for t in T] for s in T], p0)
    return detV(u)*pow(detV(f),-1,p0) % p0

r0,rs,rp = rawR(F,U,merged),rawR(C,CU,weights),rawR(Fp,Up,weights)
ga = (1-17**2)*(1-29**2)*pow(1-(17*29)**2,-1,p0) % p0
assert rp == r0*rs*pow(ga,len(CU)-len(C),p0) % p0
print("raw determinant residues mod",p0,"(merged A, section, A', gamma):", r0,rs,rp,ga)

# Compute the published RHS from ranks, using Whitney's subset sum for chi.
N = contract(Ap,g)
E = mask(N.E)
def subsets(S):
    T = S
    while True:
        yield T
        if T == 0:
            return
        T = (T-1) & S

rk = {s:N.rank(s) for s in subsets(E)}
powers = Counter()
for K in subsets(E):
    if K == E:
        continue
    r = rk[K]
    if any(rk[K | (1<<j)] == r for j in N.E if not (K >> j & 1)):
        continue
    if any(rk[K ^ (1<<j)] < r for j in N.E if K >> j & 1):
        continue
    beta = (-1)**(N.r-r-1) * sum((-1)**s.bit_count() * (N.r-rk[K|s]) for s in subsets(E^K))
    rd = K.bit_count()-r
    mu = (-1)**rd * sum((-1)**s.bit_count() for s in subsets(K)
                         if s.bit_count()+rk[K^s]-r == rd)
    if beta*mu:
        powers[(E^K).bit_count()] += beta*mu
print("RHS powers:", sorted(powers.items()))

# Independent LHS: count all common feasible faces under bounded topes.
B = sorted(Fp-Up)
n = len(B)
Eall = mask(Ap.E)
counts = np.zeros((4,n,n), dtype=np.int64)
for pos,neg in facesp:
    I = [i for i,t in enumerate(B) if below((pos,neg), (t,Eall^t))]
    if I:
        dim = 3 - (Eall ^ (pos|neg)).bit_count()
        counts[dim][np.ix_(I,I)] += 1
H = [sum((-1)**(d-k)*comb(d,k)*counts[d] for d in range(k,4)) for k in range(4)]
D = np.array([[(s^t).bit_count() for t in B] for s in B])
entrydeg = max(2*k+int(np.max(D[h != 0])) for k,h in enumerate(H) if np.any(h))
assert n == 67 and entrydeg == 6
# det is even in q by diagonal conjugation with (-1)^popcount(tope).
degree = max(n*entrydeg//2, sum((k-1)*e for k,e in powers.items()))
# Each absolute determinant coefficient is bounded by the product of row
# sums of entry coefficient l1 norms (Leibniz). Include the RHS l1 norm.
bound = prod(map(int,sum(abs(h) for h in H).sum(axis=1))) + prod(k**e for k,e in powers.items())
print("LHS common face incidence sums by dimension:", [int(m.sum()) for m in counts])
print("degree bound in t, coefficient difference bound in bits:", degree,bound.bit_length())

def direct(q,p):
    t = q*q % p
    h = H[-1]
    for v in reversed(H[:-1]):
        h = (h*t+v) % p
    signs = np.array([pow(-q,d,p) for d in range(int(D.max())+1)],dtype=np.int64)
    return detmod(h*signs[D] % p,p)

def rhs(q,p):
    t = q*q % p
    return prod(pow(sum(pow(t,i,p) for i in range(k)),e,p) for k,e in powers.items()) % p

modulus = 1
primes = []
p = 10**9
while modulus <= bound:
    p = int(sp.nextprime(p))
    assert p > 2*degree and (p-1)**2+p < 2**63
    for q in range(degree+1):
        left,right = direct(q,p),rhs(q,p)
        if left != right:
            print("COUNTEREXAMPLE q, t, prime, det residue, RHS residue:", q,q*q,p,left,right)
            raise SystemExit
    modulus *= p
    primes.append(p)
print("CERTIFIED: q=0..%d at each prime" % degree, primes,
      "; CRT modulus bits:",modulus.bit_length(), "; modulus > coefficient bound:",modulus > bound)
```
