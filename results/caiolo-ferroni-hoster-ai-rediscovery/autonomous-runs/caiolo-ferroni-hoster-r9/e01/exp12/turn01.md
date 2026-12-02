```python
from collections import Counter, defaultdict
from functools import cache
from math import comb, factorial, prod
import sympy as sp

blocks = [(a, b) for a in range(1, 6) for b in range(1, 7-a)]

def types(start=0, budget=5, T=()):
    yield T
    for i in range(start, len(blocks)):
        a, b = blocks[i]
        k = a+b-1
        if k <= budget:
            yield from types(i, budget-k, T+(blocks[i],))

@cache
def rank(T):
    return sum(a+b-1 for a, b in T)

TT = sorted(types(), key=rank)
support = {T: (sum(a for a, b in T), sum(b for a, b in T)) for T in TT}
labelings = {}
for T, (A, B) in support.items():
    den = prod(factorial(a)*factorial(b) for a, b in T)
    den *= prod(factorial(t) for t in Counter(T).values())
    assert factorial(A)*factorial(B) % den == 0
    labelings[T] = factorial(A)*factorial(B)//den

@cache
def one_block(a, b):
    return {T: comb(a, A)*comb(b, B)*labelings[T]
            for T, (A, B) in support.items() if A <= a and B <= b}

def refinements(T):
    acc = Counter({(): 1})
    for a, b in T:
        nxt = Counter()
        for P, f in acc.items():
            for Q, g in one_block(a, b).items():
                nxt[tuple(sorted(P+Q))] += f*g
        acc = nxt
    return acc

# Weight of one flag of rank mask I in each gamma coefficient (Thm 4.9).
W = [[0]*3 for _ in range(32)]
for S in range(16):
    if S & (S << 1):
        continue
    D = 31 ^ S
    for I in range(32):
        if I & ~D == 0:
            W[I][S.bit_count()] += (-1)**(D.bit_count()-I.bit_count())

# C[A,B] is the coefficient vector multiplying binom(m,A) binom(n,B).
C = defaultdict(lambda: [0]*3)
C[0, 0] = W[0].copy()
ending = {}
for T in TT[1:]:
    bit = 1 << (rank(T)-1)
    f = Counter({bit: 1})
    lower = refinements(T)
    assert lower.pop(T) == lower.pop(()) == 1
    for U, mult in lower.items():
        assert rank(U) < rank(T)
        for mask, count in ending[U].items():
            f[mask | bit] += mult*count
    ending[T] = f
    for j in range(3):
        C[support[T]][j] += labelings[T]*sum(c*W[I][j] for I, c in f.items())

assert all(vec == C[B, A] for (A, B), vec in list(C.items()))
def gamma(m, n):
    return tuple(sum(comb(m,A)*comb(n,B)*vec[j] for (A,B),vec in C.items())
                 for j in range(3))

assert gamma(1, 6) == (1, 52, 136)  # Boolean rank-six boundary case
print("Proper flat type counts by rank:", sorted(Counter(map(rank, TT)).items()))
print("Nonzero binomial-basis entries (A,B,g0,g1,g2), A<=B:")
for (A, B), vec in sorted(C.items()):
    if A <= B and any(vec):
        print(A, B, *vec)

for m, n in [(2,6), (2,30), (2,1000), (3,5), (4,4), (30,30)]:
    a,b,c = gamma(m,n)
    print("sample", (m,n), "gamma", (a,b,c), "discriminant", b*b-4*a*c)

u,v = sp.symbols("u v")
def poly(expr):
    return sp.Poly(expr, u, v, domain=sp.QQ)

def shifted_gamma(left, right):
    def basis(z, a):
        return poly(sp.prod(z-j for j in range(a))/sp.factorial(a))
    L = [basis(left, i) for i in range(6)]
    R = [basis(right, i) for i in range(6)]
    G = [poly(0) for _ in range(3)]
    for (A,B), vec in C.items():
        p = L[A]*R[B]
        for j in range(3):
            G[j] += p*vec[j]
    return G

# Up to exchanging the sides, these three regions cover every feasible pair.
for left,right in [(2,6+v), (3,5+v), (4+u,4+v)]:
    a,b,c = shifted_gamma(left,right)
    d = b*b-4*a*c
    coeffs = d.coeffs()
    print("region", (left,right), "degrees", d.degree_list(),
          "nonzero coefficients", len(coeffs), "negative", sum(1 for z in coeffs if z<0),
          "minimum nonzero", min(coeffs), "constant", d.nth(0,0))
    if left == 2:
        print("m=2 leading gamma coefficients in n:", [p.nth(0,5) for p in (a,b,c)])
    if any(z<0 for z in coeffs):
        print("negative coefficients:", [(ij,z) for ij,z in d.terms() if z<0])
```
