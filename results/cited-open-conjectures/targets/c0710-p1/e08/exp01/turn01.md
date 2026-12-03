```python
from math import gcd, isqrt, prod
from sympy import factorint

def insert(basis, x):
    while x:
        k = x.bit_length() - 1
        if k not in basis:
            basis[k] = x
            return True
        x ^= basis[k]
    return False

def pairing(x, y):
    return (x & y).bit_count() & 1

def local_class(n, p):
    assert n
    v = 0
    while n % p == 0:
        n //= p
        v ^= 1
    if p == 2:
        return (v << 2) | ((n % 8) // 2)
    return (v << 1) | int(pow(n % p, (p-1)//2, p) != 1)

def root_delta(r, roots):
    return [r-s if r != s else prod(r-t for t in roots if t != r)
            for s in roots]

def local_image(roots, p):
    width = 3 if p == 2 else 2
    basis = {}
    def add(c):
        insert(basis, c[0] | (c[1] << width))
    for r in roots:
        add([local_class(z, p) for z in root_delta(r, roots)])
    # Full rational 2-torsion: dim E(Q_p)/2E(Q_p) = 2 + [p=2].
    # Each accepted x lifts because the product is a nonzero p-adic square.
    for k in range(10):
        if len(basis) == width:
            break
        for r in roots:
            for u in range(1, max(p, 16)):
                if u % p == 0:
                    continue
                x = r + u*p**k
                if x in roots:
                    continue
                c = [local_class(x-s, p) for s in roots]
                if c[0] ^ c[1] ^ c[2] == 0:
                    add(c)
    assert len(basis) == width, (roots, p, basis)
    return width, tuple(sorted(basis.values()))

def run(A, B):
    roots = (0, -A, -B)
    primes = sorted(map(int, factorint(2*A*B*(B-A))))
    G = [-1] + primes
    m = len(G)
    rows = {}
    # At the real place x and x+A have the same Kummer sign.
    insert(rows, 1 | (1 << m))
    print("curve: y^2=x(x+%d)(x+%d)" % (A, B), "S =", primes)
    for p in primes:
        w, L = local_image(roots, p)
        c = [local_class(g, p) for g in G]
        columns = c + [z << w for z in c]
        for h in range(1, 1 << (2*w)):
            if not any(pairing(h, l) for l in L):
                insert(rows, sum(pairing(h, z) << j for j, z in enumerate(columns)))
        print("p, local basis, cumulative constraint rank:", p, L, len(rows))
    upper = 2*m - len(rows) - 2
    print("certified rank upper bound:", upper)

    def global_class(n):
        bits = int(n < 0)
        n = abs(n)
        assert n
        for j, p in enumerate(primes, 1):
            while n % p == 0:
                n //= p
                bits ^= 1 << j
        assert isqrt(n)**2 == n
        return bits

    known = {}
    def register(z, label):
        v = global_class(z[0]) | (global_class(z[1]) << m)
        assert not any(pairing(v, row) for row in rows.values())
        if insert(known, v):
            print("independent Kummer class:", label, "vector", v)

    for r in roots:
        register(root_delta(r, roots), ("2-torsion", r))

    def try_point(n, d):
        if gcd(n, d) != 1:
            return
        z = [n-s*d*d for s in roots]
        f = prod(z)
        if f <= 0:
            return
        v = isqrt(f)
        if v*v == f:
            register(z, ("x=n/d^2, y=v/d^3", n, d, v))

    if B == 570*51**2:
        # t=4X+2809, C=-(53*51*23)^2, x=(C/t+(51*23)^2)/4.
        # The two points above t=infinity give this x on the cubic.
        try_point((51*23)**2, 2)

    for d in range(1, 19):
        if len(known) == upper + 2:
            break
        if d == 1:
            ns = range(-B, 50001)
        else:
            ns = (r*d*d + offset for r in roots
                  for offset in range(-4000, 4001))
        for n in ns:
            try_point(n, d)
            if len(known) == upper + 2:
                break
    print("certified rank interval:", (max(0, len(known)-2), upper))

    reductions = []
    torsion_bound = 0
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61):
        if p in primes:
            continue
        squares = {i*i % p for i in range(1, p)}
        order = 1 + sum(1 if (v := x*(x+A)*(x+B) % p) == 0
                        else 2*int(v in squares) for x in range(p))
        reductions.append((p, order))
        torsion_bound = gcd(torsion_bound, order)
        if torsion_bound == 4:
            break
    print("good odd reductions (p,#E), gcd:", reductions, torsion_bound)

assert 53**2 - 4*52 == 51**2 and 53**2 - 4*570 == 23**2
run(52, 570)
run(52*23**2, 570*51**2)
```
