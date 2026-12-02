```python
from math import comb, factorial
from sympy import Poly, Symbol, ZZ, oo
from sympy.polys.rings import ring

# Extend the all-parameter test to higher ranks in the same pencil family.
R, v = ring("v", ZZ)
q = v + 2
y = Symbol("y")
N = 12
G = [[R.one]]
for n in range(1, N + 1):
    a = G[-1] + [R.zero]
    G.append([a[j-1] + q**j*a[j] for j in range(n + 1)])

def interval(n, counts, pg):
    h = [R.zero]*n + [(-1)**n*R.one]
    for j in range(1, n + 1):
        w = (-1)**(j+1)*counts[j]
        for k, c in enumerate(pg[n-j]):
            z = w*c
            for i in range(k, k+j+1):
                h[i] = h[i] + z
    assert not h[n] and h[:n] == h[:n][::-1]
    return h[:n]

pg = [[R.one]]
for n in range(1, N + 1):
    pg.append(interval(n, G[n], pg))

def gamma(h):
    n = len(h)-1
    g = []
    for i in range(n//2+1):
        g.append(h[i] - sum(c*comb(n-2*j, i-j) for j,c in enumerate(g)))
    return g

def dense(f):
    return [int(f.get((i,), 0)) for i in range(f.degree()+1)]

def pack(a, bits):
    out = 0
    for z in reversed(a):
        out = (out << bits) + z
    return out

def signed_digits(a, bits, degree):
    base = 1 << bits
    mask, half = base-1, base//2
    out = []
    for k in range(degree+1):
        c = a & mask
        if c >= half:
            c -= base
        out.append(c)
        a = (a-c) >> bits
    assert a == 0
    return out

def interpolation_weights(d):
    # d! times the power-basis coefficients of each Lagrange cardinal.
    weights = []
    for s in range(d+1):
        f = [(-1)**(d-s)*comb(d,s)]
        for j in range(d+1):
            if s != j:
                f = [a-j*b for a,b in zip([0]+f, f+[0])]
        weights.append(f)
    return weights

for r in range(8, N+1):
    b = G[r-1]+[R.zero]
    k = G[r-2]+[R.zero,R.zero]
    A = list(map(dense, gamma(interval(r, [a-z for a,z in zip(G[r],k)], pg))))
    C = list(map(dense, gamma(interval(r, [a-(q-1)*w+(q-2)*z
                          for a,w,z in zip(G[r],b,k)], pg))))
    m = (r-1)//2
    d = 2*m-2
    base_poly = Poly.from_list([a[0] for a in reversed(A)], y, domain=ZZ)
    root_count = int(base_poly.count_roots(-oo, 0))
    endpoint_min = min(min(a) for a in A+C)
    # D(v,u) = disc_y(A + u C). Interpolate in u at 0,...,d.
    # For each sample encode its entire v-polynomial in one integer.
    # The universal discriminant coefficient 1-norm is at most
    # (2m-1)! m^m by the Sylvester determinant (division by the formal
    # leading coefficient merely shifts its exponents).
    height = max(sum(map(abs,a))+d*sum(map(abs,c)) for a,c in zip(A,C))
    bound = factorial(2*m-1)*m**m*height**d
    bits = bound.bit_length()+2
    degree = d*max(len(a)-1 for a in A+C)
    av, cv = [pack(a,bits) for a in A], [pack(c,bits) for c in C]
    values = []
    for s in range(d+1):
        g = [a+s*c for a,c in zip(av,cv)]
        val = int(Poly.from_list(g[::-1], y, domain=ZZ).discriminant())
        values.append(signed_digits(val,bits,degree))
    weights = interpolation_weights(d)
    denom = factorial(d)
    cols = []
    for j in range(d+1):
        col = [sum(weights[s][j]*values[s][i] for s in range(d+1))
               for i in range(degree+1)]
        assert all(c % denom == 0 for c in col)
        while col and not col[-1]:
            col.pop()
        cols.append([c//denom for c in col])

    print("rank",r,"base negative roots",root_count,"of",m,
          "endpoint gamma minimum coefficient in p-2",endpoint_min,flush=True)
    print("disc by u-power: (degree in p-2, minimum coefficient, #negative)",
          [(len(a)-1,min(a) if a else None,sum(z<0 for z in a)) for a in cols],
          flush=True)
    print("universal strict certificate:",
          root_count == m and endpoint_min > 0
          and all(a and a[0]>0 and min(a)>=0 for a in cols),flush=True)
```
