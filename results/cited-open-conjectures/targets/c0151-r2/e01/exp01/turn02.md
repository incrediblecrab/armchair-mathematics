```python
import itertools
import sympy as S

t, a, b, c, d, x = S.symbols("t a b c d x")
w = [a, b, c, d, d, c, b]
edges = [(j, k) for j, k in itertools.combinations(range(7), 2)
         if (k-j) % 7 in (1, 2, 5, 6)]
def edge_sum(v):
    return sum(v[j]*v[k] for j, k in edges)

# Check a uniform gap certificate on each cone where bag i is smallest.
for i in range(4):
    v = [t if z == w[i] else t+z for z in w]
    y = [z-t for z in v]
    n, Y = sum(v), sum(y)
    m, my = edge_sum(v), edge_sum(y)
    N = [k for k in range(7) if (k-i) % 7 in (1, 2, 5, 6)]
    ei = v[i]*sum(v[k] for k in N)
    path = [(i+3*j) % 7 for j in range(1, 7)]
    pairs = list(zip(path[::2], path[1::2]))
    assert all(tuple(sorted(pair)) not in edges for pair in pairs)
    Z = [y[j]+y[k] for j,k in pairs]
    missing = S.expand(sum(p*q for p,q in itertools.combinations(Z,2))-my)
    assert all(co >= 0 for co in S.Poly(missing,a,b,c,d).coeffs())
    cert = (2*t**2 + t*Y + 3*t*(Y-sum(y[k] for k in N))
            + sum((p-q)**2 for p,q in itertools.combinations(Z,2)) + 6*missing)
    assert S.expand(2*n**2-6*m-3*ei-cert) == 0
    print("minimum bag", i, "independent pairs", pairs,
          "missing cross-edge weight after subtracting t:", missing)
print("All four polynomial identities verified: 2n²-6m-3e_i >= 2t²+t(n-7t).")

A,B,C,D = 1,1,13,24
n = A+2*(B+C+D)
E = S.Matrix([[0,2*B,2*C,0],[A,B,C,D],[A,B,0,2*D],[0,B,2*C,D]])
O = S.Matrix([[-B,C,D],[B,0,0],[B,0,-D]])
boxes = [[(1399281,1399284),(50258367,50258370)],[(3541824,3541827)]]
upper = 0
for M, ints in zip((E,O),boxes):
    p = M.charpoly(x).as_poly()
    assert S.gcd(p,p.diff()).degree() == 0
    assert p.count_roots(0,S.oo) == len(ints)
    for l,u in ints:
        l,u = S.Rational(l,10**6),S.Rational(u,10**6)
        assert p.eval(l)*p.eval(u)<0 and p.count_roots(l,u)==1
        upper += u**2
    print("polynomial",p.as_expr(),"simple positive root intervals / 10^6:",ints)
print("n =", n, "strict upper bound for 9s+/(4n²):",9*upper/(4*n**2))
```
