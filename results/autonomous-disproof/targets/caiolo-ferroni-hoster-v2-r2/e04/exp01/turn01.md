```python
from functools import cache
from itertools import combinations
import sympy as s

q, m, x, p, u = s.symbols("q m x p u")

@cache
def gb(n, k):
    if not 0 <= k <= n:
        return s.Integer(0)
    if k == 0 or k == n:
        return s.Integer(1)
    return s.expand(gb(n-1, k-1) + q**k * gb(n-1, k))

# Every nonhorizontal affine flat spans its intersection with the slab
# because m >= 2. Only horizontal flats in excluded slices disappear.
N = [s.expand(q**(4-k)*gb(4,k) - (q-m)*q**(3-k)*gb(3,k))
     for k in range(4)] + [s.Integer(1)]

# From the definitions C H* = A, with A_j=(-x)^j and
# C_j=(-1)^j(1+...+x^j). Above a surviving nonempty k-flat,
# all superspaces survive, giving a vector-space interval of rank 4-k.
def C(j):
    return (-1)**j * sum(x**i for i in range(j+1))

V = [s.Integer(1)]
for j in range(1,5):
    V.append(s.expand((-x)**j - sum(gb(j,i)*C(i)*V[j-i]
                                    for i in range(1,j+1))))
H = s.Poly((-x)**5 - sum(N[k]*C(k+1)*V[4-k] for k in range(5)), x)
a = H.nth(0)
b = s.expand(H.nth(1) - 4*a)
c = s.expand(H.nth(2) - 6*a - 2*b)
assert H == s.Poly(a*(1+x)**4 + b*x*(1+x)**2 + c*x**2, x)

# Independent flag-h computation, starting at the least flat of a flag.
def flag(J):
    if not J:
        return 1
    dims = [r-1 for r in J]
    return N[dims[0]] * s.prod(gb(4-i,j-i) for i,j in zip(dims,dims[1:]))

def beta(J):
    return sum((-1)**(len(J)-h)*flag(I) for h in range(len(J)+1)
               for I in combinations(J,h))

abc2 = (beta((1,2,3,4)), sum(beta(J) for J in ((2,3,4),(1,3,4),(1,2,4))),
        beta((2,4)))
assert all(s.expand(v-w) == 0 for v,w in zip((a,b,c),abc2))
for label, v in zip("abc",(a,b,c)):
    print(label, "=", s.collect(s.factor(v),m))
    P = s.Poly(v.subs(m,p*q), q)
    print("  degree and leading coefficient at m=pq:", P.degree(), P.LC())

sep = s.expand(-4*a + 2*q*b - q*q*c)  # -4G(-q/2)
assert all(s.degree(v,m) <= 1 for v in (a,b,c,sep))
for endpoint in (2,q):
    print("m =", endpoint)
    for name,v in (("a",a),("c",c),("-4G(-q/2)",sep)):
        z = v.subs(m,endpoint)
        print(name, "factor:", s.factor(z),
              "coeffs ascending in q-2:", s.Poly(z.subs(q,u+2),u).all_coeffs()[::-1])
for Q,M in [(2,2),(3,2),(5,2),(5,3),(5,5)]:
    A,B,C2 = (v.subs({q:Q,m:M}) for v in (a,b,c))
    print((Q,M), "gamma:", (A,B,C2), "D:", B*B-4*A*C2,
          "collision ratio:", s.Rational(B*B,4*A*C2))
```
