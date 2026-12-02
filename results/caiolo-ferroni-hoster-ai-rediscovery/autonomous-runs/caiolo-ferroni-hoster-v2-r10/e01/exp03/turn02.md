```python
from math import comb, factorial
import sympy as sp

# Independent check from the incidence definitions, without using the flag rule.
# Z_q(s,t)=q^(rank(t)-rank(s)). The twisted reverse kernel is Z_{-x}^{-1} Z_{-1}.
# Hence H* = D^{-1} Z_{-x}, with D(s,t)=(-1)^d (1+x+...+x^d).
def partitions(v):
    if not v:
        yield ()
        return
    bit = 1 << (v-1)
    for blocks in partitions(v-1):
        yield blocks + (bit,)
        for i, block in enumerate(blocks):
            yield blocks[:i] + (block | bit,) + blocks[i+1:]

info = {}
for blocks in partitions(9):
    r = 9 - len(blocks)
    if r > 6:
        continue
    e = support = 0
    for block in blocks:
        if block.bit_count() == 1:
            continue
        left, right = block & 7, block >> 3
        if not left or not right:
            break
        support |= right
        e |= sum(left << (3*j) for j in range(6) if right & (1 << j))
    else:
        assert e not in info
        info[e] = (r, support)

# U[F] is the polynomial D^{-1}(bottom,F), computed by U D = delta.
U = {0: [1]}
Hcols = [[0]*7 for _ in range(7)]
for e, (r, support) in sorted(info.items(), key=lambda item: item[1][0]):
    if e:
        u = [0]*(r+1)
        f = (e-1) & e
        while True:
            if f in U:
                d = r - info[f][0]
                for i, v in enumerate(U[f]):
                    for j in range(d+1):
                        u[i+j] -= (-1)**d * v
            if f == 0:
                break
            f = (f-1) & e
        U[e] = u
    b = support.bit_count()
    if support == (1 << b)-1:
        # Eliminate U[top] from (U Z_{-x})(bottom,top) using (U D)(bottom,top)=0.
        # Each proper F then contributes (-1)^r U[F](1+...+x^(6-r)).
        for i, v in enumerate(U[e]):
            for j in range(7-r):
                Hcols[b][i+j] += (-1)**r * v

A = []
for h in Hcols:
    gamma = []
    for i in range(4):
        gamma.append(h[i]-sum(gamma[j]*comb(6-2*j,i-j) for j in range(i)))
    assert all(h[i] == sum(gamma[j]*comb(6-2*j,i-j) for j in range(4)
                           if 0 <= i-j <= 6-2*j) for i in range(7))
    A.append(gamma)
print("Direct incidence gamma rows:", *map(list, zip(*A)), sep="\n")
print("Direct H*_6, ascending:", [sum(comb(6,b)*Hcols[b][i] for b in range(7))
                                   for i in range(7)])

# Compact sign certificate. Clear denominators before taking coefficient minima.
k = sp.symbols("k")
basis = [sp.prod(k+6-i for i in range(b)) * (720//factorial(b)) for b in range(7)]
for p, q, sign in [(-4,1,-1), (-1,1,1), (-1,8,-1), (0,1,1)]:
    poly = sp.Poly(sign*sum(basis[b]*sum(A[b][j]*p**j*q**(3-j) for j in range(4))
                            for b in range(7)), k, domain=sp.ZZ)
    print("t, sign, min coefficient of sign*720*q^3*G_(6+k)(t):",
          sp.Rational(p,q), sign, min(poly.all_coeffs()))
```
