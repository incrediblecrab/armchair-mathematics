```python
from fractions import Fraction as F
from math import gcd, prod

target = F(89, 325)

def plane_coefficients(q, N):
    h, b = q - 1, q * (q - 1) // 2
    delta = [F(0)] * (N + 1)
    for d in range(1, N + 1):
        if h % d:
            continue
        # In x=z^d, L[j] is [x^j] x C'_d/C_d.
        L = [0] + [F(-(h + (2*b if j % 2 == 0 else 0)) // d,
                      q**(d*j) - 1) for j in range(1, N//d + 1)]
        c = [F(1)]
        for k in range(1, N//d + 1):
            c.append(sum(L[j] * c[k-j] for j in range(1, k+1)) / k)
        if d == 1:
            prefix = F(0)
            for n in range(N+1):
                delta[n] = 2*prefix + c[n]
                prefix += c[n]
        else:
            phi = sum(gcd(i, d) == 1 for i in range(1, d+1))
            for k in range(1, N//d + 1):
                delta[d*k] += phi * c[k]
    return delta

q, n = 4, 6
v = plane_coefficients(q, n)[n]
print("first (n,q), A/B, 325A-89B:", (n,q), v, 325*v.numerator-89*v.denominator)

# Independent class count: the only allowed degree patterns in dimension 6
# are 6, 5+1, and 3+3. Index irreducibles by Frobenius orbits of exponents.
def irreducibles_by_norm(r):
    M = q**r - 1
    seen = set()
    counts = [0]*(q-1)
    for a in range(M):
        if a in seen:
            continue
        i, size = a, 0
        while i not in seen:
            seen.add(i)
            size += 1
            i = i*q % M
        if size == r:
            counts[a % (q-1)] += 1
    return counts

I3, I5, I6 = map(irreducibles_by_norm, (3,5,6))
Q = q**3
pairs = I3[0]*(I3[0]-1)//2 + I3[1]*I3[2]
terms = {
    "6": F((q-1)*I6[0], q**6-1),
    "5+1": F(sum(I5), q**5-1),
    "distinct cubics": F((q-1)*pairs, (Q-1)**2),
    "same cubic, single block": F((q-1)*I3[0], Q*(Q-1)),
    "same cubic, two blocks": F((q-1)*I3[0], (Q**2-1)*(Q**2-Q)),
}
assert sum(terms.values()) == v
order = prod(q**n-q**i for i in range(n)) // ((q-1)*gcd(n,q-1))
assert (order*v).denominator == 1
print("norm counts:", I3, I5, I6)
print("class contributions:", {k:str(x) for k,x in terms.items()})
print("PSL order, derangements:", order, int(order*v))

rows = []
N = 40
for q in (4,2,8,16,32,64,128,256,512,1024):
    vals = plane_coefficients(q, N)
    assert vals[3] == (1-F(gcd(3,q-1), q*q+q+1))/3
    group_rows = [(vals[n], n, q) for n in range(5,N+1)]
    rows.extend(group_rows)
    best, n, _ = min(group_rows)
    print("q, minimizing n, min (floor in millionths), n=40 (floor in millionths):",
          q, n, best*10**6//1, vals[N]*10**6//1)
    if q == 4:
        print("PSL_3m(4), floor in millionths:",
              [(n, vals[n]*10**6//1) for n in range(6,N+1,3)])
best, n, q = min(rows)
print("cases, strict hits:", len(rows), sum(x < target for x,_,_ in rows))
print("global minimum (n,q), A/B, gap:", (n,q), best, best-target)
```
