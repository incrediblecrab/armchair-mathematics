```python
from math import comb, factorial
from time import monotonic
from sympy import ZZ, Poly, Symbol
from sympy.polys.rings import ring
from sympy.polys.euclidtools import dup_discriminant

R, q = ring("q", ZZ)
one, zero = R.one, R.zero

def evaluate(a, z):
    v = 0
    for c in reversed(a):
        v = v*z + c
    return v

def disc_at(B, p):
    # B[i] is the ascending p-coefficient list of [y^(d-i)]F.
    return int(dup_discriminant([ZZ(evaluate(a, p)) for a in B], ZZ))

def exact_disc(B):
    d = len(B)-1
    if d <= 1:
        return [1]
    A = max(sum(map(abs, a)) for a in B)
    # Bound every coefficient by the l1 norm of the Sylvester determinant.
    # F is monic, so its discriminant equals the signed resultant.
    bound = factorial(2*d-1) * A**(d-1) * (d*A)**d
    width = (2*bound+1).bit_length()
    base = 1 << width
    v = disc_at(B, base)
    D = []
    while v:
        c = v % base
        if c >= base//2:
            c -= base
        assert abs(c) <= bound
        D.append(c)
        v = (v-c) >> width
    assert D and all(evaluate(D, p) == disc_at(B, p) for p in (-1, 0, 1, 2))
    return D

def shift(a, s):
    v = []
    for c in reversed(a):
        v = [s*u+w for u, w in zip(v+[0], [0]+v)]
        v[0] += c
    return v[:-1] if v and v[-1] == 0 else v

def variations(a):
    s = [c > 0 for c in a if c]
    return sum(x != y for x, y in zip(s, s[1:]))

H, gauss, K = [[one]], [one], [None, [one]]
clock = monotonic()
for n in range(1, 17):
    gauss = [one] + [gauss[j-1]+q**j*gauss[j] for j in range(1,n)] + [one]
    if n > 1:
        a = K[-1]
        K.append([q**(n-1)*u-v for u,v in zip([zero]+a, a+[zero])])
    h = [zero]*n
    for j in range(1,n+1):
        for i,k in enumerate(K[j]):
            w = gauss[j]*k
            for l,b in enumerate(H[n-j]):
                h[i+l] = h[i+l]+w*b
    assert h == h[::-1]
    H.append(h)
    N, d = comb(n,2), (n-1)//2
    residual = list(h)
    B = []
    for i in range(d+1):
        g = residual[i]
        # p=1/q, B_i(p)=q^(i-N)*gamma_i(q).
        a = [0]*(N-i+1)
        for (e,), c in g.items():
            assert 0 <= N-i-e < len(a) and c > 0
            a[N-i-e] = int(c)
        while a and not a[-1]:
            a.pop()
        assert a and a[0] > 0
        B.append(a)
        for k in range(n-2*i):
            residual[i+k] = residual[i+k] - g*comb(n-1-2*i,k)
    assert B[0] == [1] and not any(residual)
    D = exact_disc(B)
    # E(u)=(u+2)^deg(D)*D(1/(u+2)); positive u means q>2.
    E = shift(D[::-1], 2)
    assert E[0] == sum(c * 2**(len(D)-1-i) for i,c in enumerate(D))
    var = variations(E)
    print("r,d,deg_p(disc), endpoint sign, Descartes variations for q>2:",
          (n,d,len(D)-1,(E[0]>0)-(E[0]<0),var),
          "elapsed", round(monotonic()-clock, 2), flush=True)
    if n == 5:
        print("rank 5: B_i(p) ascending =", B,
              "D(p) ascending =", D, flush=True)
    if var:
        u = Symbol("u")
        P = Poly.from_list(E[::-1], u, domain=ZZ)
        print("exact exceptional q-2 isolators (interval,multiplicity):",
              P.intervals(inf=0), flush=True)
    if monotonic()-clock > 205:
        break
```
