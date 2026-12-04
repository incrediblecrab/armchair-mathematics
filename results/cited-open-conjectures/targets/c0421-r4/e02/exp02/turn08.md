```python
from math import prod
import sympy as s

# Can ANY consecutive triple's Frobenius score equal m at an admissible
# prime? Compute a uniform differential certificate, including bad primes.
x, N = s.symbols("x N")
u = 1-x*x
delta = lambda f: u*s.diff(f, x)
# n is the middle rank, N=n(n+1), P=P_n, v=(1-x^2)P'.
# For Y=(P^3,P^2*v,P*v^2,v^3)^t the Legendre equation gives delta Y=M Y.
M = s.Matrix([[0,3,0,0],[-N*u,0,2,0],[0,-2*N*u,0,1],[0,0,-3*N*u,0]])
# Contiguous-rank identities give H=N*P_{n-1}*P_n*P_{n+1}=rows[0] Y.
rows = [s.Matrix([[N*x*x,x,-1,0]])]
for i in range(4):
    rows.append((rows[-1].applyfunc(delta) + rows[-1]*M).applyfunc(s.expand))

A = []
for i in range(5):
    minor = s.Matrix.vstack(*(row for k,row in enumerate(rows) if k!=i))
    A.append(s.expand((-1)**i * minor.det(method="domain-ge")))
assert sum((a*v for a,v in zip(A,rows)), s.zeros(1,4)).applyfunc(s.expand) == s.zeros(1,4)
at_one = [s.factor(a.subs(x,1)) for a in A]
assert at_one == [0,0,0,0,108*N**4]
print("A_i(1) of annihilator D=sum A_i delta^i:", at_one)
bounds = []
for a in A:
    f = s.Poly(a,x)
    bounds.append((min(k for (k,),_ in f.terms()), f.degree()))
print("orders at x=0 and x-degrees for A_0,...,A_4:", bounds)
B = max(hi+i for i,(lo,hi) in enumerate(bounds))
vmin = min(lo-1-i for i,(lo,hi) in enumerate(bounds))

# If coverage is full then H=(1+x^(p-1))*L=L+x^p*(L/x).
# deg L<=3*(m-1)-(p-1)=(p-7)/2 and L(1)=N/2 != 0.
# Since delta(x^p)=0 in char p, D(L)=-x^p D(L/x). The first side
# has degree <=deg L+B while the second has order at zero >=p+vmin.
cutoff = 2*(B-vmin)-7
print("deg D(L) <= deg L +", B, "; ord_0 D(L/x) >=", vmin,
      "; supports disjoint for all p >", cutoff)
# Thus both sides are zero above cutoff. Then D annihilates L-L/x,
# which has a simple zero at 1. For any f with a simple zero at 1,
# delta^i f = (-2)^i f mod (x-1)^2. Therefore Df cannot vanish.
print("simple-zero obstruction, coefficient multiplying f modulo (x-1)^2:",
      s.factor(sum(a*(-2)**i for i,a in enumerate(at_one))))

for n in range(2, 9):
    nn = n*(n+1)
    H = s.Poly(nn*prod(s.legendre(r,x) for r in (n-1,n,n+1)),x)
    ds = [H]
    for _ in range(4):
        ds.append(s.Poly(u,x)*ds[-1].diff())
    assert sum((s.Poly(a.subs(N,nn),x)*f for a,f in zip(A,ds)),s.Poly(0,x)).is_zero

# Direct check of every remaining admissible (prime, triple), without any
# separability/good reduction assumptions. Include the triples starting at 0,1.
exceptions = []
pairs = 0
best = s.Rational(-1)
best_rows = []
for pp in s.primerange(3, max(3, cutoff)+1):
    p = int(pp)
    m = (p-1)//2
    nr = [c for c in range(1,p) if pow(c,m,p)==p-1]
    hits = [set() for _ in range(m+1)]
    for c in nr:
        a = b = 1
        for r in range(2,m+1):
            a,b = b, ((2*r-1)*(c if r%2==0 else 1)*b-(r-1)**2*a) % p
            if b==0:
                hits[r].add(c)
    for j in range(m-1):
        U = set.union(*hits[j:j+3])
        pairs += 1
        if len(U)==m:
            exceptions.append((p,j,{r:sorted(hits[r]) for r in range(j,j+3)}))
        ratio = s.Rational(len(U),m)
        if ratio > best:
            best, best_rows = ratio,[]
        if ratio == best:
            best_rows.append((p,j,len(U),m))
print("small-prime admissible triples checked, full-coverage exceptions, peak and ties:",
      pairs,exceptions,best,best_rows)
```
