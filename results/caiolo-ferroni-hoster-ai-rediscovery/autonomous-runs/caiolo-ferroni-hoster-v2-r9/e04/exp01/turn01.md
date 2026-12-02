```python
from itertools import combinations, permutations
from math import comb, gcd
import sympy as S

x, t, n, h, u, y, s = S.symbols("x t n h u y s")

def choose(z, k):
    return S.prod(z-j for j in range(k)) / S.factorial(k)

# Z(a)[F,J] = a^d. The twisted reversed kernel is Z(-x)^(-1) Z(-1).
# Hence W H* = Z(-x), where W[F,J] = (-1)^d (1+x+...+x^d).
W = [(-1)**d * sum(x**j for j in range(d+1)) for d in range(6)]

# Compute the bottom row of W^(-1). Below rank 4 all intervals
# from the bottom are Boolean. A size-k hyperplane restricts to U(4,k).
F = [S.Integer(1)]
for d in range(1, 4):
    F.append(S.expand(-sum(comb(d,j)*F[j]*W[d-j] for j in range(d))))

def hyperplane_entry(k):
    return S.expand(-sum(comb(k,j)*F[j]*W[4-j] for j in range(4)))

K = choose(n, 4)
H = sum(choose(n,j)*F[j]*((-x)**(5-j)-W[5-j]) for j in range(4))
H += (K-5*h)*hyperplane_entry(4) + h*hyperplane_entry(5)
H = S.Poly(H, x)
A = H.nth(0)
B = S.expand(H.nth(1)-4*A)
C = S.expand(H.nth(2)-6*A-2*B)
G = A+B*t+C*t**2
assert S.Poly(A*(1+x)**4+B*x*(1+x)**2+C*x**2, x) == H
print("per-block change to H*:", S.factor(S.diff(H.as_expr(), h)))
print("per-block change to G:", S.diff(G, h).expand())

basis = [0]*4
for p in permutations(range(4)):
    D = {i for i in range(3) if p[i] > p[i+1]}
    if not any(i+1 in D for i in D):
        basis[p[0]] += t**len(D)
weights = [K-choose(n-1-i,3-i)-(i+1)*h for i in range(4)]
assert S.expand(G-sum(a*b for a,b in zip(weights,basis))) == 0
print("permutation basis:", basis)
print("16 times basis at -1/4:", [16*p.subs(t,-S.Rational(1,4)) for p in basis])

# Independently build each actual lattice and solve W H* = Z(-x)
# down its top column. Five evaluations determine the whole quartic.
def masks(N, k):
    return [sum(1 << i for i in a) for a in combinations(range(N), k)]

def direct(N, low, four, blocks, covered):
    levels = low + [list(four-covered)+blocks, [(1 << N)-1]]
    rank = {v:i for i,L in enumerate(levels) for v in L}
    above = {v:[] for v in rank}
    for v in rank:
        if v:
            a = (v-1) & v
            while True:
                if a in rank:
                    above[a].append((v,rank[v]-rank[a]))
                if a == 0:
                    break
                a = (a-1) & v
    result = []
    for z in range(5):
        w = [(-1)**d*sum(z**i for i in range(d+1)) for d in range(6)]
        col = {}
        for a in reversed(rank):
            col[a] = (-z)**(5-rank[a])-sum(w[d]*col[b] for b,d in above[a])
        result.append(col[0])
    return result

abc = S.lambdify((n,h), [24*q for q in (A,B,C)], "math", cse=True)
# Use integer expressions even if lambdify would emit rational constants.
integer_abc = [S.Poly(24*q,n,h,domain=S.ZZ).terms() for q in (A,B,C)]
def coefficients(N,j):
    vals = [sum(int(c)*N**i*j**k for (i,k),c in terms) for terms in integer_abc]
    assert all(v % 24 == 0 for v in vals)
    return tuple(v//24 for v in vals)

count = 0
for N in range(6,13):
    if gcd(5,N) != 1:
        continue
    low = [masks(N,k) for k in range(4)]
    four = set(masks(N,4))
    packing = [sum(1 << i for i in a) for a in combinations(range(N),5) if sum(a)%N == 0]
    assert len(packing)*N == comb(N,5)
    covered = set()
    for j in range(len(packing)+1):
        a,b,c = coefficients(N,j)
        vals = direct(N,low,four,packing[:j],covered)
        assert vals == [a*(1+z)**4+b*z*(1+z)**2+c*z*z for z in range(5)]
        assert a > 0 and c > 0 and 16*a-4*b+c < 0
        count += 1
        if j < len(packing):
            v = packing[j]
            facets = {v^(1 << i) for i in range(N) if v & (1 << i)}
            assert len(facets) == 5 and not (covered & facets)
            covered.update(facets)
    print("full packing: n,h,(A,B,C),discriminant =", N,j,(a,b,c),b*b-4*a*c)
print("explicit lattices agreeing at all five evaluations:",count)

# Test sharp *finite-parameter* bounds on R=B^2/(4AC), not just its limit.
# Set n=6+u and h=hmax*y/(1+y); y=infinity gives the full packing.
hmax = choose(n-1,4)/5
def lift(q):
    return S.expand(((1+y)*q.subs(h,0)+y*hmax*S.diff(q,h)).subs(n,6+u))

a,b,c = map(lift,(A,B,C))
for name,expr in [("R > 121/20",5*b*b-121*a*c), ("R < 121/16",121*a*c-4*b*b)]:
    den,P = S.Poly(expr,u,y).clear_denoms(convert=True)
    print(name, "positive scaling =",den)
    for k in range(3):
        row = S.Poly(P.as_expr().coeff(y,k),u)
        print("  y degree", k, "coefficients in ascending u:", list(reversed(row.all_coeffs())))

lim = [S.cancel(q.subs(h,s*K)/K).limit(n,S.oo) for q in (A,B,C)]
a,b,c = lim
R = b*b/(4*a*c)
print("limiting (A,B,C)/K:",lim)
print("limiting discriminant/K^2:",S.expand(b*b-4*a*c))
print("limiting R endpoints and derivative:",R.subs(s,0),R.subs(s,S.Rational(1,5)),S.factor(S.diff(R,s)))
```
