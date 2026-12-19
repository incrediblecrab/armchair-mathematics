```python
from itertools import permutations
from math import lcm
from sympy import Poly, factorint, symbols

# Can the same six centers, ±1, ±2, ±4, rule out the entire family?
# Their three paired rows are successive Frobenius squares in characteristic 2.
X = symbols("X")
P = lambda expr: Poly(expr, X, modulus=2)
x, one, zero = P(X), P(1), P(0)

def root_order(f):
    n = 2**f.degree() - 1
    def xp(k):
        a, b = one, x.rem(f)
        while k:
            if k & 1:
                a = (a*b).rem(f)
            b = (b*b).rem(f)
            k //= 2
        return a
    assert xp(n) == one
    for q in factorint(n):
        while n % q == 0 and xp(n//q) == one:
            n //= q
    return n

for chi3 in (1, -1):
    exps = [(-2,-1,2,3), (-3,-1,3,5),
            (-3,-1,5,7) if chi3 == 1 else (-7,-3,1,5)]
    shift = -min(min(v) for v in exps)
    C = [P(sum(X**(j+shift) for j in v)).exquo(P((X+1)**4)) for v in exps]
    D = zero
    for i,j,k in permutations(range(3)):
        D += C[i] * C[j]**2 * C[k]**4
    product, stripped = one, one
    for mask in range(1,8):
        f = sum((C[j] for j in range(3) if mask >> j & 1), zero)
        assert f != zero
        product *= f
        while f.eval(0) == 0:
            f = f.exquo(x)
        stripped *= f
    assert D == product
    orders = [(f.degree(), root_order(f), e) for f,e in stripped.factor_list()[1]]
    bound = lcm(*(n for deg,n,e in orders))
    print("chi(3), normalized columns:", chi3, [f.as_expr() for f in C])
    print("stripped determinant degree; (factor degree, root order, multiplicity):",
          stripped.degree(), sorted(orders))
    print("lcm of possible nonzero root orders:", bound,
          "prime root orders:", [n for n in sorted({v for _,v,_ in orders})
                                 if n > 1 and len(factorint(n)) == 1 and n in factorint(n)])
    assert stripped.degree() < (79-1)//2

# Independent exact determinant from actual, unnormalized chord lists.
for p in (79, 127):
    I = {i*i % p for i in range(p)}
    full = (1 << p)-1
    def mul(a,b):
        ans = 0
        while a:
            lo = a & -a
            t = lo.bit_length()-1
            ans ^= ((b << t) & full) | (b >> (p-t))
            a ^= lo
        return ans
    def paired(c):
        row = [0]*3
        for h in (c,-c):
            for r in range(1,(p+1)//2):
                if (h+r)%p in I and (h-r)%p in I:
                    for col,k in enumerate((2,3,4)):
                        for s in (-1,1):
                            for j in range(k):
                                row[col] ^= 1 << ((s*k*h+(k-1-2*j)*r)%p)
        return row
    a,b,c = map(paired,(1,2,4))
    assert b == [mul(v,v) for v in a] and c == [mul(v,v) for v in b]
    d = 0
    for i,j,k in permutations(range(3)):
        d ^= mul(a[i],mul(b[j],c[k]))
    if d >> (p-1):
        d ^= full
    assert d
    print("p, fixed center triple, determinant reduced modulo Phi_p:", p, (1,2,4), hex(d))
```
