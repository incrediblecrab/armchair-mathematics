```python
from collections import Counter, defaultdict
from functools import cache
from itertools import accumulate, product
from math import prod
from sympy import ZZ, Symbol, cyclotomic_poly
from sympy.polys.rings import ring

R, q = ring("q", ZZ)
residuals = ((2,2,2,2,1), (2,2,2,2,0), (2,2,2,1,1))

@cache
def hooks(S, i, j):
    # Zero-based cell coordinates; return the two exponents in b_S(c).
    arm = S[i] - j - 1
    leg = sum(w > j for w in S[i+1:])
    return arm + 2*(leg+1), arm + 1 + 2*leg

@cache
def cell_product(S):
    return Counter(hooks(S,i,j)[0] for i,w in enumerate(S) for j in range(w))

@cache
def psi(L, M):
    # Branch P_L to P_M: product of b_M/b_L in changed rows, unchanged columns.
    changed_cols = {j for i in range(len(L)) for j in range(M[i], L[i])}
    e = Counter()
    for i in range(len(L)):
        if L[i] == M[i]:
            continue
        for j in range(M[i]):
            if j not in changed_cols:
                c, d = hooks(M,i,j)
                C, D = hooks(L,i,j)
                e.update((c,D))
                e.subtract((d,C))
    return e

@cache
def factor(d, m):
    return (1-q**d)**m

def expand(e):
    assert all(m >= 0 for m in e.values())
    return prod((factor(d,m) for d,m in e.items() if m), start=R.one)

def interlaces(L, M):
    return all(L[i] >= M[i] >= low for i,low in enumerate(L[1:]+(0,)))

def compute(mu):
    n = sum(mu)
    terms, denominator = [], Counter()
    for rho in product(*(range(low,high+1) for low,high in zip(mu[1:]+(0,),mu))):
        for nu in residuals:
            if not interlaces(rho,nu):
                continue
            e = cell_product(mu).copy()
            e[1] -= n
            e.subtract(cell_product(nu))
            e.update(psi(mu,rho))
            e.update(psi(rho,nu))
            shift = 0
            for i,w in enumerate(nu):
                for j in range(w):
                    # (-1)^|nu| times the residual evaluation contributes
                    # q^j (1-q^(2(i+1)-j)) per cell, before division by c_nu.
                    shift += j
                    e[2*(i+1)-j] += 1
            terms.append((sum(nu),n-sum(rho),shift,e))
            for d,m in e.items():
                denominator[d] = max(denominator[d], -m)

    den = expand(denominator)
    A = defaultdict(lambda: R.zero)
    for r,i,shift,e in terms:
        e.update(denominator)
        A[r,i] += q**shift * expand(e)
    for (r,i),p in list(A.items()):
        assert p == A.get((r,n-r-i), R.zero), (mu,r,i,"x/y asymmetry")

    for h in (6,7):
        for u in range(2,mu[0]+1):
            v = n-h-u
            lam = (u,v)+(1,)*h
            if not 2 <= v <= u or any(x>y for x,y in zip(
                accumulate(lam), accumulate(mu+(0,)*(len(lam)-len(mu))))):
                continue
            # A[r,i]/den = [x^i y^(n-r-i) z^r] (-1)^r F.
            if h == 7:
                num = A[9,u-1] - A[9,u]
            else:
                num = A[8,u-1] - A[8,u] + A[9,u] - A[9,u-2]
            yield (u,v,h), num.exquo(den)

def describe_factorization(p):
    lo = min(d for (d,) in p)
    rem = p.exquo(q**lo)
    cycl = {}
    for d in range(2,33):
        phi = R.from_expr(cyclotomic_poly(d,Symbol("q")))
        while True:
            quo, r = divmod(rem,phi)
            if r:
                break
            rem = quo
            cycl[d] = cycl.get(d,0)+1
    return lo, cycl, str(rem)

total = zeros = negatives = gaps = 0
for a,b in [(7,5),(6,4),(6,5),(7,4),(8,4),(8,5)]:
    mu = (a,b,2,2,1)
    print("mu", mu, "(u,v,h): [lowest degree, highest degree, minimum on interval, sum at q=1]")
    for target,p in compute(mu):
        total += 1
        if not p:
            zeros += 1
            print(target, "zero")
            continue
        lo,hi = min(d for (d,) in p), max(d for (d,) in p)
        cs = [int(p.get((d,),0)) for d in range(lo,hi+1)]
        neg = [(lo+i,c) for i,c in enumerate(cs) if c<0]
        negatives += len(neg)
        gaps += cs.count(0)
        print(target, [lo,hi,min(cs),sum(cs)], "negative terms "+str(neg) if neg else "")
        if (a,b)==(7,5) and target in ((6,5,6),(5,5,7)):
            print("  factorization (q-valuation, cyclotomic multiplicities, remaining factor):",
                  describe_factorization(p))
print("TOTAL", total, "zero polynomials", zeros, "negative terms", negatives, "interior zeros", gaps)
```
