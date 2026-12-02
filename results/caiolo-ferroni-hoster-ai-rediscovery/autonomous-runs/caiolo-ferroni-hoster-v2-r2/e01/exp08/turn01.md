```python
from functools import cache
from math import comb, factorial, prod
from sympy import ZZ
from sympy.polys.rings import ring

R, u, v = ring("u,v", ZZ)
q, n = u + 2, v + 5

@cache
def gaussian(d, h):
    if h == 0 or h == d:
        return R.one
    return gaussian(d-1, h-1) + q**h * gaussian(d-1, h)

def add_product(out, low, weight, length):
    # Add weight * low(x) * (1 + ... + x^(length-1)).
    for j, p in enumerate(low):
        term = weight * p
        for k in range(length):
            out[j+k] = out[j+k] + term

def gamma120(c):
    # B_st=(-x)^gap, C_st=(-1)^gap. The twisted kernel is B^{-1}C.
    # Thus B(H*)^{-1}=(xB-C)/(x-1), with entries (-1)^gap [gap+1]_x.
    # Invert this last matrix by lower-flat counts, calling its inverse F.
    F = {(0, 0): [R.one]}
    for r in range(1, 6):
        for d in range(min(c, r)+1):
            a = r-d
            if c == 2 and a == 0:
                continue
            out = [R.zero for _ in range(r+1)]
            for (h, i), low in F.items():
                k = r-h-i
                if k <= 0 or h > d or i > a:
                    continue
                count = gaussian(d,h) * comb(a,i) * q**((d-h)*i)
                add_product(out, low, (-1)**(k+1)*count, k+1)
            assert out == out[::-1]
            F[d,a] = out

    # H*=FB. Combining the top term of F with FB shortens [k+1]_x to [k]_x.
    # Multiply by 5! to keep the symbolic binomial(n,i) integral in v.
    H = [R.zero for _ in range(6)]
    for (h,i), low in F.items():
        k = 6-h-i
        choose120 = (120//factorial(i)) * prod(n-j for j in range(i))
        count120 = gaussian(c,h) * choose120 * q**((c-h)*i)
        add_product(H, low, (-1)**(k+1)*count120, k)
    assert H == H[::-1]
    A = H[0]
    B = H[1]-5*A
    C = H[2]-10*A-3*B
    return A,B,C

def slice_v(P, value):
    out = {}
    for (i,j), a in P.items():
        out[i] = out.get(i,0) + int(a)*value**j
    return {i:a for i,a in out.items() if a}

def at(P, q0, n0):
    return sum(a*(q0-2)**i for i,a in slice_v(P,n0-5).items())

def summary(coeffs):
    vals = list(coeffs.values())
    return (len(vals), sum(t < 0 for t in vals), min(vals, default=0))

for c, n0 in [(4,3),(2,5)]:
    A,B,C = gamma120(c)
    D = B*B-4*A*C
    print("\nc =", c, "central points:", c == 4)
    print("summaries = (nonzero coefficients, negative coefficients, minimum)")
    print("q>=2, n>=5 shifted monomials, in order 120A,120B,120C,14400Delta:",
          [summary(P) for P in (A,B,C,D)])
    print("discriminant bidegree:", tuple(max(k[j] for k in D) for j in (0,1)))
    for n1 in range(n0, 6):
        print("n =", n1, "shifted univariate summaries:",
              [summary(slice_v(P,n1-5)) for P in (A,B,C,D)])
        vals = [at(P,2,n1) for P in (A,B,C)]
        assert all(t % 120 == 0 for t in vals)
        print("q=2 gamma:", [t//120 for t in vals], "Delta:", at(D,2,n1)//14400)

    if any(t < 0 for t in D.values()) or any(
        any(t < 0 for t in slice_v(D,m-5).values()) for m in range(n0,5)
    ):
        ns = list(range(n0,101)) + [128,256,512,1024,4096,65536,2**24]
        qs = [2,3,4,5,7,8,9,11,13,16,19,23,27,31,32,49,64,81,125,256,1024,65536]
        hit = None
        for m in ns:
            row = slice_v(D,m-5)
            for p in qs:
                delta120sq = sum(t*(p-2)**i for i,t in row.items())
                if delta120sq < 0:
                    hit = (p,m,[at(P,p,m)//120 for P in (A,B,C)],delta120sq//14400)
                    break
            if hit:
                break
        print("negative specialization (q,n,gamma,Delta):", hit)
```
