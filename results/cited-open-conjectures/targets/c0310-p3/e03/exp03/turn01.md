```python
from functools import cache
from itertools import combinations, permutations
from math import comb, factorial, prod

K = 8
one = (1,) + (0,) * K
st = [[0] * (K + 1) for _ in range(K + 1)]
st[0][0] = 1
for j in range(1, K + 1):
    for h in range(1, j + 1):
        st[j][h] = st[j-1][h-1] + h * st[j-1][h]

@cache
def H(q, r, s):
    # Taylor coefficients of q^S D((1+y)/q), through y^8.
    if r == 0:
        return one
    if r == 1:
        p = list(one)
        for h in range(1, s + 1):
            b = s + 1 - h
            a = q*h + b
            for j in range(min(K, h), 0, -1):
                p[j] = a*p[j] + b*p[j-1]
            p[0] *= a
        return tuple(p)
    a, b, c = (H(q, r-1, s+i) for i in range(3))
    den = H(q, r-2, s+2)
    assert den[0] != 0
    p = []
    for j in range(K + 1):
        v = sum(a[i]*c[j-i] - b[i]*b[j-i] for i in range(j+1))
        v -= sum(den[i]*p[j-i] for i in range(1, j+1))
        coeff, rem = divmod(v, den[0])
        assert rem == 0
        p.append(coeff)
    return tuple(p)

@cache
def signed_perms(n):
    return [(p, (-1)**sum(p[i] > p[j] for j in range(n) for i in range(j)))
            for p in permutations(range(n))]

def principal(W, A):
    return sum(sign * prod(W[u][A[p[i]]] for i, u in enumerate(A))
               for p, sign in signed_perms(len(A)))

print("r s S 1/x | principal signs (+,0,-) | floor(W01/W00) | det(q^S W) mod 1000000007")
flags = []
for r in (12, 16, 20):
    for s in (r+5, r+9):
        S = r*(s+r-1)
        for q in (8, 2, 1):
            p = H(q, r, s)
            # M below is q^S times the requested Euler moments.
            M = [sum(st[j][h]*factorial(h)*p[h] for h in range(j+1))
                 for j in range(K+1)]
            if q == 1:
                for j in (1, 3, 5, 7):
                    assert sum(comb(j,h)*2**h*(-S)**(j-h)*M[h]
                               for h in range(j+1)) == 0
            W = [[S*M[u+v+1] - M[u+v+2] for v in range(4)] for u in range(4)]
            minors = [(A, principal(W, A)) for n in range(1, 5)
                      for A in combinations(range(4), n)]
            signs = tuple(sum((v > 0) - (v < 0) == z for _, v in minors)
                          for z in (1, 0, -1))
            mean_floor = W[0][1] // W[0][0] if W[0][0] else None
            print(r, s, S, q, signs, mean_floor, minors[-1][1] % 1000000007, flush=True)
            flags.extend((r, s, q, A) for A, v in minors if v < 0)
print("Negative principal minors requiring coefficient recovery:", flags)
```
