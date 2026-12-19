```python
from itertools import combinations
from collections import Counter
from math import comb, factorial
from time import monotonic
import sympy as s

k, n, g = s.symbols("k n g")
one = s.Poly(1, k, n, domain=s.ZZ)
K, N = one*k, one*n
D = N - 2*K
X = s.Poly(n, n, domain=s.ZZ)
started = monotonic()
shared, unresolved = Counter(), []
projected = []
stats = Counter()

def product(items):
    p = one
    for v in items:
        p *= v
    return p

def equations(A, e):
    w, L, U = A[-1], A[1], A[-2]
    # Subtract the squared centered coordinate at each endpoint in turn.
    # Common falling/rising factorials removed here are positive in the domain.
    def term(i, l, u):
        return ((-1)**(i-l) * (D-2*i)**e
                * product(N-K-j for j in range(l, i))
                * product(K+j for j in range(i+1, u+1)))
    lo = sum(i*(D-i)*term(i, L, w) for i in A[1:])
    hi = sum((w-i)*(D-w-i)*term(i, 0, U) for i in A[:-1])
    return lo.primitive()[1], hi.primitive()[1]

def resultant(p, q):
    # The total-degree Bezout bound also bounds the degree in n.
    # Constant k-leading coefficients guarantee exact specialization.
    for f in (p, q):
        assert all(j == 0 for (i,j), c in f.terms() if i == f.degree(k))
    bound = int(p.total_degree()*q.total_degree())
    def at(t):
        return int(p.eval(n, t).resultant(q.eval(n, t)))
    vals = [at(t) for t in range(bound+1)]
    R, basis = X*0, X**0
    for j in range(bound+1):
        a, rem = divmod(vals[0], factorial(j))
        assert not rem
        R += basis*a
        vals = [b-a for a,b in zip(vals, vals[1:])]
        basis *= X-j
    assert R.eval(bound+1) == at(bound+1) and not R.is_zero
    return R.primitive()[1]

def integer_roots(f, w):
    roots = set()
    for j in range(-w-3, 2*w+2):
        while f.degree() > 0 and f.eval(j) == 0:
            roots.add(j)
            f = f.exquo(X-j)
    if f.degree() > 0:
        roots.update(int(z) for z in f.ground_roots() if z.q == 1)
    return roots

def search(A, e):
    w = A[-1]
    p, q = equations(A, e)
    h = p.gcd(q)
    roots = set()
    if h.total_degree() > 0:
        for f, mult in h.factor_list()[1]:
            expr = f.as_expr()
            shifted = s.Poly(expr.subs(n, 2*k+2*w+1+g), k, g)
            coeffs = shifted.coeffs()
            if shifted.TC() and (min(coeffs)>0 or max(coeffs)<0):
                shared["excluded by strict sign"] += 1
            elif f.degree(k) == 0:
                roots.update(int(z) for z in s.Poly(expr,n).ground_roots() if z.q == 1)
                shared["vertical"] += 1
            else:
                unresolved.append((A, e, str(expr), str(shifted.as_expr())))
        p1, q1 = p.exquo(h), q.exquo(h)
    else:
        p1, q1 = p, q
    R = resultant(p1, q1)
    roots |= integer_roots(R, w)
    stats["systems"] += 1
    stats["max resultant degree"] = max(stats["max resultant degree"], R.degree())
    if A == (0,1,2):
        print("example", A, "parity", e, "common factor", h.as_expr(),
              "residual resultant", s.factor(R.as_expr()), flush=True)
    for t in sorted(roots):
        if t < 2*w+1 or t % 2 != e:
            continue
        stats["admissible n before k recovery"] += 1
        if len(projected) < 12:
            projected.append((A,e,t))
        H = p.eval(n,t).gcd(q.eval(n,t))
        ks = (range((t-1)//2-w+1) if H.is_zero else
              [int(z) for z in H.ground_roots() if z.q == 1])
        for b in sorted(ks):
            if b < 0 or 2*(b+w) >= t:
                continue
            support = sorted({v for i in A for v in (b+i,t-b-i)})
            S = tuple(sum((-1)**(v-j)*comb(t-3,v-j) for v in support
                          if 0 <= v-j <= t-3) for j in range(4))
            assert S == (0,0,0,0)
            constant = len(support) == t+1
            stats["constant" if constant else "counterexample"] += 1
            print("WINDOW CERTIFICATE", "constant" if constant else "COUNTEREXAMPLE",
                  "n",t,"k",b,"A",A,"support",support,"S",S, flush=True)

for w in range(2,13):
    for a in range(1,w):
        for e in (0,1):
            search((0,a,w),e)
    print("triples complete through width",w,dict(stats),
          "unresolved",len(unresolved),"seconds",round(monotonic()-started,1), flush=True)

for w in range(3,8):
    for size in range(2,w):
        for inner in combinations(range(1,w),size):
            for e in (0,1):
                search((0,*inner,w),e)
    print("denser masks complete through width",w,dict(stats),
          "unresolved",len(unresolved),"seconds",round(monotonic()-started,1), flush=True)

print("common-factor inspection",dict(shared),"unresolved",unresolved[:20])
print("sample projected integer roots (A,e,n)",projected)
```
