```python
from collections import Counter
import sympy as s

a, m = s.symbols("a m")
x = m / 2

def B(u, j):
    return s.prod(u-i for i in range(j)) / s.factorial(j)

def subspaces(n):
    zero = frozenset({0})
    seen, todo = {zero}, [zero]
    while todo:
        U = todo.pop()
        for v in range(1, 1 << n):
            if v not in U:
                V = U | frozenset(v ^ w for w in U)
                if V not in seen:
                    seen.add(V)
                    todo.append(V)
    return seen

def dim(U):
    return len(U).bit_length() - 1

def elementary(indices):
    p = [1]
    for i in indices:
        p = [u + 2**i*v for u,v in zip(p+[0], [0]+p)]
    return p

def check(spaces, n, k=None):
    # Contract a generic vector of the coordinate k-space K after adjoining it.
    # A subspace U fails to be a flat precisely when K/(U intersect K) has dimension 1.
    K = None if k is None else frozenset(range(1 << k))
    flats = [(U, dim(U)-int(K is not None and K <= U)) for U in spaces
             if K is None or k-dim(U & K) != 1]
    atoms, lines, pts = [[U for U,r in flats if r == i] for i in (1,2,3)]
    N = len(atoms)
    c = {U: sum(V <= U for V in atoms)-1 for U in lines+pts}
    assert (N-1) % 2 == 0 and all(v % 2 == 0 for v in c.values())

    # Direct signed Euler calculation on the paper's rank-four wonderful model:
    # blow up P^3 first at the points, then along the disjoint strict transforms
    # of the lines. A line through t blown-up points has normal O(1-t)^2.
    A = a + x*(N-1)
    direct = B(A-1,3) - sum(count*B(x*v,3) for v,count in
                              Counter(c[P] for P in pts).items())
    line_types = Counter()
    for J in lines:
        incident = [P for P in pts if J < P]
        line_types[c[J],len(incident),sum(c[P] for P in incident)] += 1
    for (v,t,w),count in line_types.items():
        b = x*v
        direct += count*(B(b,2)*(1-A+x*w) + 2*B(b+1,3)*(1-t))
    direct = s.Poly(direct, a, m, domain=s.QQ)

    if k is None:
        mu = elementary(range(1,n))
    else:
        left, right = elementary(range(1,k))[:-1], elementary(range(k,n))
        mu = [sum(u*v for i,u in enumerate(left) for h,v in enumerate(right)
                  if i+h == j) for j in range(4)]
    predicted = sum(mu[j]*B(x+j-1,j)*B(a-1,3-j) for j in range(4))
    assert direct == s.Poly(predicted, a, m, domain=s.QQ)
    expr = direct.as_expr()
    print("parent PG(%d,2), k=%s:" % (n-1,k),
          "flat counts", (N,len(lines),len(pts)), "unsigned reduced coefficients", mu,
          "scores at m=1, a=0,1,2:", [expr.subs({m:1,a:i}) for i in range(3)])

check(subspaces(4),4)
spaces = subspaces(5)
for k in range(2,6):
    check(spaces,5,k)
```
