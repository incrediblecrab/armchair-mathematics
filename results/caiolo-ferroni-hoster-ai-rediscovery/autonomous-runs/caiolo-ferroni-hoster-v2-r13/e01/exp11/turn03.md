```python
from math import comb, factorial
from time import monotonic
from sympy import ZZ, Poly, Rational, Symbol, oo
from sympy.polys.rings import ring
from sympy.polys.euclidtools import dup_discriminant

R, p = ring("p", ZZ)
z, u = R.zero, R.one
y = Symbol("y")
H, K, row = [[u]], [None, [u]], [u]

def horner(a, v):
    s = 0
    for c in reversed(a):
        s = s*v + c
    return s

def disc(B, v):
    return int(dup_discriminant([ZZ(horner(b, v)) for b in B], ZZ))

def disc_poly(B):
    # F(y,p) = sum_i B_i(p)*y^(d-i) is monic.
    d = len(B)-1
    if d < 2:
        return [1]
    A = max(sum(map(abs, b)) for b in B)
    bound = factorial(2*d-1)*A**(d-1)*(d*A)**d  # Sylvester determinant l1 bound
    base = 1 << (2*bound+1).bit_length()
    value = disc(B, base)
    D = []
    while value:
        c = value % base
        if 2*c >= base:
            c -= base
        assert abs(c) <= bound
        D.append(c)
        value = (value-c)//base
    assert D and all(horner(D, s) == disc(B, s) for s in (-1, 0, 1, 2))
    return D

start = monotonic()
for n in range(1, 17):
    # h_n(p,x) = p^binom(n,2) H_n(1/p,x), with p=1/q.
    row = [u] + [row[j-1]+p**j*row[j] for j in range(1,n)] + [u]
    if n > 1:
        a = K[-1]
        K.append([v-p**(n-1)*w for v,w in zip([z]+a, a+[z])])
    h = [z]*n
    for j in range(1,n+1):
        for i,k in enumerate(K[j]):
            w = row[j]*k
            for l,b in enumerate(H[n-j]):
                h[i+l] = h[i+l]+w*b
    assert h == h[::-1] and h[0] == u
    H.append(h)
    rem, B = h.copy(), []
    d = (n-1)//2
    for i in range(d+1):
        g = rem[i]
        # B_i = p^(-i) [t^i] gamma(h_n;t).
        assert g and all(e >= i and c > 0 for (e,),c in g.items())
        b = [0]*(int(g.degree())-i+1)
        for (e,),c in g.items():
            b[e-i] = int(c)
        assert b[0] > 0
        B.append(b)
        for k in range(n-2*i):
            rem[i+k] = rem[i+k]-comb(n-1-2*i,k)*g
    assert B[0] == [1] and not any(rem)
    D = disc_poly(B)
    # E(s)=(s+2)^deg(D)*D(1/(s+2)), s=q-2.
    E = []
    for c in D:
        E = [2*v+w for v,w in zip(E+[0], [0]+E)]
        E[0] += c
    assert E[0] == sum(c << (len(D)-1-i) for i,c in enumerate(D))
    signs = [c > 0 for c in E if c]
    changes = sum(a != b for a,b in zip(signs,signs[1:]))
    F2 = Poly.from_list([horner(b,Rational(1,2)) for b in B], y, domain="QQ")
    count = F2.count_roots(-oo,0) if d else 0
    print("r,d,deg D,sign E(0),Descartes changes,negative roots at q=2:",
          n,d,len(D)-1,(E[0]>0)-(E[0]<0),changes,count,flush=True)
    if n == 5:
        print("rank 5: B_i ascending =", B, "disc ascending =", D, flush=True)
    if changes or not E[0]:
        P = Poly.from_list(E[::-1], y, domain=ZZ)
        print("isolating intervals for exceptional q-2:", P.intervals(inf=0), flush=True)
    if monotonic()-start > 180:
        break
```
