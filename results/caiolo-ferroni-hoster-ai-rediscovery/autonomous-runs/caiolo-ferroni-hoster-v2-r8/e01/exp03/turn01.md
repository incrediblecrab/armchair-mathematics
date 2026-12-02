```python
from math import comb
from sympy import ZZ, Poly, Rational, symbols, primerange
from sympy.polys.rings import ring

R, u, v = ring("u,v", ZZ)
q, n = u + 2, v + 2
zero, one = R.zero, R.one

def mul(a, b):
    c = [zero] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            c[i+j] = c[i+j] + ai*bj
    return c

G = [[one]]
for d in range(1, 7):
    G.append([one] + [G[d-1][k-1] + q**k*G[d-1][k]
                      for k in range(1, d)] + [one])

# On a rank-k subspace interval, chi = product_i (x-q^i).
# Its sign-twisted reverse divided by x-1 is product_{i=1}^{k-1}(q^i*x-1).
# Convolve this reduced kernel with P to implement H* = -bar(kernel)^(-1).
K = {1: [one]}
for k in range(2, 7):
    K[k] = mul(K[k-1], [-one, q**(k-1)])
P = [[one]]
for d in range(1, 7):
    h = [zero]*d
    for k in range(1, d+1):
        for i, c in enumerate(mul(K[k], P[d-k])):
            h[i] = h[i] + G[d][k]*c
    assert h == h[::-1] and h[0] == q**comb(d, 2)
    P.append(h)

H = [n*c for c in mul([one, one], P[6])]
for j in range(1, 6):
    weight = n*q**j*G[5][j] + G[5][j-1]
    for i, c in enumerate(mul(P[j], P[6-j]), 1):
        H[i] = H[i] + weight*c
assert H == H[::-1]

rem = H[:]
gamma = []
for k in range(4):
    c = rem[k]
    gamma.append(c)
    for j in range(7-2*k):
        rem[k+j] = rem[k+j] - c*comb(6-2*k, j)
assert not any(rem)
d, c, b, a = gamma
D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def val(F, Q, N):
    return sum(z*(Q-2)**i*(N-2)**j for (i,j), z in F.items())

print("q=n=2: H ascending", [val(f,2,2) for f in H])
print("q=n=2: Gamma ascending", [val(f,2,2) for f in gamma],
      "discriminant", val(D,2,2))
print("shifted Gamma: minimum nonzero coefficient in each", [min(f.values()) for f in gamma])
print("shifted discriminant rows: v-power, u-degree range, term count, min coeff, constant in u")
for j in range(5):
    row = {i:z for (i,k),z in D.items() if k == j}
    if row:
        print(j, (min(row),max(row)), len(row), min(row.values()), row.get(0,0))

if min(D.values()) > 0 and D.get((0,0),0) > 0:
    print("GLOBAL CERTIFICATE: disc Gamma strictly positive for all real q,n >= 2")
else:
    t = symbols("t")
    qs = set()
    for p in primerange(2, 512):
        Q = p
        while Q <= 512:
            qs.add(Q)
            Q *= p
    for Q in sorted(qs):
        coeff = [sum(z*(Q-2)**i for (i,k),z in D.items() if k == j) for j in range(5)]
        f = Poly.from_list(coeff[::-1], t, domain=ZZ)
        if f.is_zero:
            print("identically zero discriminant at q =", Q)
            continue
        tests = {0}
        if min(coeff) < 0:
            for (lo, hi), mult in f.intervals(eps=Rational(1,4)):
                tests.update(range(max(0,int(lo.floor())-1), max(0,int(hi.ceiling())+2)))
        hits = [v0 for v0 in sorted(tests) if f.eval(v0) < 0]
        if hits:
            N = hits[0]+2
            print("HIT q,n =", Q,N, "Gamma ascending", [val(g,Q,N) for g in gamma],
                  "disc", val(D,Q,N), "H ascending", [val(h,Q,N) for h in H])
            break
    else:
        print("No negative discriminant for any integer n>=2 at all",len(qs),"prime powers q<=512")
```
