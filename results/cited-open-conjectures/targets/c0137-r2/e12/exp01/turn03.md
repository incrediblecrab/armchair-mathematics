```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from math import gcd
import sympy as s

x = s.symbols("x")
H = 189
assert 4**174 > 2**72 * 3**174  # h >= 190 is impossible for M >= 4/3.

# Independent index enumeration. Seven distinct primes force h >= 1440.
# With at most six, n/h = 2^(omega-1) prod p/(p-1) <= 30030/180.
N = H*30030//180
phi = list(range(N+1))
omega = [0]*(N+1)
for p in range(2,N+1):
    if phi[p] == p:
        for j in range(p,N+1,p):
            phi[j] -= phi[j]//p
            omega[j] += 1
G = defaultdict(list)
for n in range(2,N+1):
    if phi[n] >= 8 and 2*phi[n] <= H*(1<<omega[n]):
        G[phi[n]].append(n)
pairs = [(d,n,m) for d in sorted(G) for n,m in combinations(G[d],2)]
print("Independent totient sieve:", N, "index ceiling;", len(pairs), "pairs", flush=True)
assert len(pairs) == 8296

@cache
def P(n):
    return s.cyclotomic_poly(n,x,polys=True).set_domain(s.ZZ)
@cache
def weights(n):
    # Ascending coefficients of L_0=1,L_1,L_2,... in the trace.
    a = P(n).all_coeffs()
    return tuple(map(int,a[len(a)//2::-1]))
K = max(d for d,n,m in pairs)//2
@cache
def cheb(k,r):
    a = [2*int(r==0), k if r==0 else int(r==1)]
    lower = cheb(k,r-1) if r else None
    for j in range(2,K+1):
        a.append(k*a[-1]-a[-2]+(lower[j-1] if r else 0))
    return a
@cache
def ev(n,k,r):
    w = weights(n)
    return sum(a*b for a,b in zip(w,cheb(k,r))) - (w[0] if not r else 0)
@cache
def divis(v):
    return tuple(map(int,s.divisors(v)))
def possible(n,m,k,positive):
    r = 0
    while True:
        v = ev(n,k,r)+ev(m,k,r)
        if v:
            a = divis(abs(v))
            return a if positive else tuple(b for j in a for b in (j,-j))
        r += 1
        assert r <= phi[n]//2
@cache
def at(n,k):
    return int(P(n).eval(k))
def horner(a,k):
    z=0
    for c in a:
        z=z*k+c
    return z
@cache
def target(f):
    F = s.Poly.from_list(f,x,domain=s.ZZ)
    return F.is_irreducible and not F.is_cyclotomic

# No modular quartic sieve in this independent pass. Interpolate quartics
# directly on all pairs; their fourth forward difference must equal 24*A.
stat = Counter()
hits = []
for d,n,m in pairs:
    U,V,W,Y,Z = [possible(n,m,k,abs(k)==2) for k in (-2,-1,0,1,2)]
    Z = set(Z)
    for u,v,w,y in product(U,V,W,Y):
        if (v+y)%2:
            continue
        for A in (1,2):
            z = 24*A-u+4*v-6*w+4*y
            if z not in Z:
                continue
            C = (v+y)//2-A-w
            odd = (y-v)//2
            B,r = divmod(z-16*A-4*C-2*odd-w,6)
            E = odd-B
            if r or gcd(A,B,C,E,w)!=1:
                continue
            stat["primitive quartics"] += 1
            half = (A,B,4*A+C,3*B+E,6*A+2*C+w)
            f = half+half[-2::-1]
            for k in (2,3):
                val = horner(f,k)
                if not val or (at(n,k)+at(m,k))%val:
                    break
            else:
                stat["passing both integer evaluations"] += 1
                if not target(f):
                    continue
                stat["irreducible noncyclotomic divisors to test"] += 1
                F = s.Poly.from_list(f,x,domain=s.ZZ)
                S = P(n)+P(m)
                Q,R = S.div(F,auto=False)
                if not R.is_zero:
                    continue
                Cpart = s.Poly(1,x,domain=s.ZZ)
                for L,e in Q.factor_list()[1]:
                    if L.is_cyclotomic:
                        Cpart *= L**e
                residual = S.exquo(Cpart)
                after = residual.exquo(F)
                assert Cpart*F*after == S
                hits.append((d,n,m,half,int(after.degree())))
                if after.degree()>0:
                    print("COUNTEREXAMPLE:",n,m,S.factor_list(),flush=True)

print("Independent interpolation counts:",dict(stat))
print("All (D,n,m,leading octic half,degree after stripping and dividing once):",hits)
print("Hits:",len(hits),"; positive-degree cofactors:",sum(int(row[-1]>0) for row in hits))
orders = sorted({int(r) for e in range(1,5) for sign in (-1,1)
                 for r in s.divisors(2**e+sign) if phi[int(r)]>=8})
print("Nonunit possible odd orders at D>=8:",orders)
for r in orders:
    print("Mirror",r,2*r,"factorization:",(P(r)+P(2*r)).factor_list())

# A short independent irreducibility certificate for the highest-D hit:
# reversal of its trace is Eisenstein at 2, and the trace has an interior
# real zero, where t^2-4 is negative and hence cannot be a field square.
T = s.Poly(2*x**4-8*x**2+1,x,domain=s.ZZ)
F = s.Poly(2*x**8-3*x**4+2,x,domain=s.ZZ)
assert T.eval(0)>0>T.eval(1)
assert P(32)+P(40)==P(3)*P(6)*P(12)*F
print("(32,40): cyclotomic part =", (P(3)*P(6)*P(12)).as_expr(),
      "; residual =", F.as_expr(), "; reversed trace = x^4-8*x^2+2")
```
