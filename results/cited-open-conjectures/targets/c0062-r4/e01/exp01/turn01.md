```python
from collections import Counter
from functools import cache
from itertools import permutations
from math import comb, factorial
import sympy as sp
from sympy.polys.rings import ring

R, q, t = ring("q,t", sp.ZZ)
sources = [(4, 3, 1), (4, 2, 2), (3, 3, 2)]
def partitions(n, cap):
    if not n:
        yield ()
    for a in range(min(n, cap), 0, -1):
        for p in partitions(n-a, a):
            yield (a,) + p

def dominates(p, r):
    return all(sum(p[:i]) >= sum(r[:i]) for i in range(1, 9))

parts = [p for p in partitions(8, 4)
         if p[0] >= 3 and any(dominates(lam, p) for lam in sources)]
N = max(map(len, parts))
delta = tuple(range(N-1, -1, -1))
def pad(p):
    return p + (0,) * (N-len(p))

@cache
def orbit(p):
    return sorted(set(permutations(pad(p))))

# Coefficients of x^(nu+delta) in Vandermonde*m_beta and
# Vandermonde*D_1(m_beta), respectively. Scaling variable i by t
# in the Vandermonde supplies t^v_i for its exponent permutation v.
@cache
def entries(nu, beta):
    target = tuple(a+b for a, b in zip(pad(nu), delta))
    m, D = 0, R.zero
    for u in orbit(beta):
        v = tuple(a-b for a, b in zip(target, u))
        if tuple(sorted(v, reverse=True)) != delta:
            continue
        sign = (-1)**sum(v[i] < v[j] for i in range(N) for j in range(i+1, N))
        m += sign
        D += sign * sum((q**a * t**b for a, b in zip(u, v)), R.zero)
    return m, D

def eigen(p):
    return sum((q**a * t**b for a, b in zip(pad(p), delta)), R.zero)

def integral_factor(p):
    c = R.one
    for i, row in enumerate(p):
        for j in range(1, row+1):
            c *= 1-q**(row-j)*t**(1+sum(a >= j for a in p[i+1:]))
    return c

def charge(word):
    total = 0
    while word:
        pos, index = -1, 0
        used = set()
        for v in range(1, max(word)+1):
            choices = [i for i, a in enumerate(word) if a == v]
            if not choices:
                break
            nxt = next((i for i in choices if i > pos), choices[0])
            index += int(nxt < pos)
            total += index
            used.add(nxt)
            pos = nxt
        word = [a for i, a in enumerate(word) if i not in used]
    return total

@cache
def kostka(shape, content):
    cells = [(i,j) for i,a in enumerate(shape) for j in range(a)]
    remaining, tab, counts = list(content), {}, Counter()
    def fill(h):
        if h == len(cells):
            w = [tab[i,j] for i,a in enumerate(shape) for j in reversed(range(a))]
            counts[charge(w)] += 1
            return
        i,j = cells[h]
        low = max(tab.get((i,j-1), 1), tab.get((i-1,j), 0)+1)
        for v in range(low, len(content)+1):
            if remaining[v-1]:
                remaining[v-1] -= 1
                tab[i,j] = v
                fill(h+1)
                remaining[v-1] += 1
                del tab[i,j]
    fill(0)
    return sum((c*t**h for h,c in counts.items()), R.zero)

@cache
def bin7(h):
    return comb(h+7, 7) if h >= 0 else 0

def coefficient(terms, k, d):
    return sum(c*bin7(d-i*k-j) for (i,j),c in terms)

# Integer monomial coefficients of 7!*binomial(x,r), low degree first.
scale = factorial(7)
basis = []
falling = [1]
for r in range(8):
    basis.append([a*(scale//factorial(r)) for a in falling])
    falling = [a-r*b for a,b in zip([0]+falling, falling+[0])]

x = sp.Symbol("x")
@cache
def sign_test(coeffs):
    # x=k-K. Isolate all real roots on the admissible ray. Testing
    # integers adjacent to each isolator also samples each root-free gap.
    P = sp.Poly.from_list(list(reversed(coeffs)), x, domain=sp.ZZ)
    if P.is_zero:
        return True, 0, None
    roots = P.intervals(inf=0, eps=sp.Rational(1,4)) if P.degree() else []
    points = {0}
    for (lo, hi), mult in roots:
        points.update(range(max(0, int(sp.floor(lo))-1), int(sp.ceiling(hi))+2))
    bad = next((u for u in sorted(points) if P.eval(u) < 0), None)
    return False, len(roots), bad

totals = Counter()
example = None
def check_edges(lam, mu, F):
    global example
    terms = tuple(sorted((ij, int(c)) for ij,c in F.items()))
    if not terms:
        totals["zero_F"] += 1
        print(lam, mu, "F=0")
        return
    B = max(j for (i,j),c in terms)
    K = max(11, B+3)
    edges = sorted({(i,j+s) for (i,j),c in terms for s in (-1,0,1)
                    if i or j+s >= 0})
    totals["nonzero_F"] += 1
    zeros = roots = finite_count = 0
    def certificate(k, d):
        summands = [(i,j,c,bin7(d-k*i-j)) for (i,j),c in terms if k*i+j <= d]
        val = sum(c*b for i,j,c,b in summands)
        assert val < 0
        print("COUNTEREXAMPLE:", lam, mu, "k,d,coefficient =", k,d,val,
              "F terms =", terms, "included (i,j,f_ij,binom) =", summands, flush=True)
        raise SystemExit
    for k in range(1, K):
        for d in sorted({A*k+h for A,h in edges if A*k+h >= 0}):
            finite_count += 1
            if coefficient(terms, k, d) < 0:
                certificate(k,d)
    for A,h in edges:
        active = [((i,j),c) for (i,j),c in terms if i < A or (i == A and j <= h)]
        assert active == [(ij,c) for ij,c in terms if ij[0]*K+ij[1] <= A*K+h]
        values = [coefficient(active, k, A*k+h) for k in range(K, K+8)]
        coeffs = [0]*8
        for row in basis:
            for j,a in enumerate(row):
                coeffs[j] += a*values[0]
            values = [b-a for a,b in zip(values, values[1:])]
        assert sum(a*8**j for j,a in enumerate(coeffs)) == scale*coefficient(
            terms, K+8, A*(K+8)+h)
        zero, nr, bad = sign_test(tuple(coeffs))
        zeros += int(zero)
        roots += nr
        if bad is not None:
            certificate(K+bad, A*(K+bad)+h)
        if (lam == (4,3,1) and mu == (3,2,1,1,1) and
            A == 1+min(i for (i,j),c in terms) and
            h == min(j for (i,j),c in terms if i == A)):
            example = (lam,mu,A,h,K,sp.factor(sum(a*x**j for j,a in enumerate(coeffs))/scale))
    totals.update(edges=len(edges), zero_edges=zeros, admissible_roots=roots,
                  finite_degrees=finite_count)
    print(lam, mu, "terms,B,K,edges,zero_edges,admissible_roots,finite_degrees =",
          len(terms),B,K,len(edges),zeros,roots,finite_count, flush=True)

for lam in sources:
    interval = [p for p in parts if dominates(lam,p)]
    c, e = integral_factor(lam), eigen(lam)
    mon, schur = {}, {}
    for nu in interval:
        m_diag, d_diag = entries(nu,nu)
        assert m_diag == 1 and d_diag == eigen(nu)
        higher = [b for b in mon if dominates(b,nu)]
        if nu == lam:
            mon[nu] = c
        else:
            numerator = R.zero
            for b in higher:
                m, D = entries(nu,b)
                numerator += (D-m*e)*mon[b]
            mon[nu] = numerator.exquo(e-eigen(nu))
        schur[nu] = mon[nu] + sum((entries(nu,b)[0]*mon[b] for b in higher), R.zero)
    for mu in interval:
        if mu == lam:
            continue
        F = sum((a*kostka(rho,mu) for rho,a in schur.items() if dominates(rho,mu)), R.zero)
        assert all(i > 0 for i,j in F)
        def diagonal(G):
            return sum((a*t**(i+j) for (i,j),a in G.items()), R.zero)
        assert diagonal(F) == diagonal(c)*kostka(lam,mu)
        if (lam,mu) == ((4,3,1),(4,2,2)):
            assert F == q*(1-t)**3*(1-t**2)*(1-q**3*t**3)*(1-q**2*t**2)**2*(1-q*t**2)
        check_edges(lam,mu,F)
print("TOTALS:", dict(totals))
print("Example (lambda,mu,A,h,K,coefficient in x=k-K):", example)
```
