```python
from itertools import accumulate
from math import comb, factorial
from time import monotonic

def gamma_rows(N):
    c, R = [0, 1], [None, [1]]
    for n in range(2, N + 1):
        c = [0] + [(n-1)*c[k] + c[k-1] for k in range(1, n)] + [1]
        d = n-2
        diff, h = [0]*(d+2), [0]*(d+1)
        for k in range(1, n):
            gap = n-k
            for j, a in enumerate(R[k]):
                w = c[k]*a
                h[j] += w
                if gap > 1:
                    diff[j+1] += w
                    diff[j+gap] -= w
        R.append(list(accumulate(diff))[:-1])
        if n < 80 and n != 8:
            continue
        h = [a+b for a, b in zip(h, R[n])]
        assert h == h[::-1] and h[0] == factorial(n-1)
        g = []
        for i in range(d//2 + 1):
            v = h[i]
            g.append(v)
            for j in range(d-2*i+1):
                h[i+j] -= v*comb(d-2*i, j)
        assert not any(h) and min(g) > 0
        yield n, g

def certify(g, p):
    # Every pair encloses an exact coefficient, with common denominator 2**p.
    S = 1 << p
    def monic(row):
        l, u = row[0]
        j = u.bit_length()
        L, U = (S << j)//u, ((S << j)+l-1)//l
        return [(S, S)] + [(a*L >> j, (b*U+(1 << j)-1) >> j)
                            for a, b in row[1:]]
    v = g[::-1]
    d = len(v)-1
    A = monic([(a, a) for a in v])
    B = monic([(a*(d-i), a*(d-i)) for i, a in enumerate(v[:-1])])
    while len(B) > 1:
        # Monic A,B of consecutive degrees: -rem(A,B)=(t+s)*B-A.
        sl, su = A[1][0]-B[1][1], A[1][1]-B[1][0]
        if sl < 0:
            return False
        C = []
        for i in range(2, len(A)):
            l, u = B[i] if i < len(B) else (0, 0)
            l += (sl*B[i-1][0] >> p) - A[i][1]
            u += ((su*B[i-1][1]+S-1) >> p) - A[i][0]
            if l <= 0:
                return False
            C.append((l, u))
        A, B = B, monic(C)
    return True  # Positive leading and constant terms at every degree down to zero.

start = monotonic()
last, max_p = None, 0
for n, g in gamma_rows(256):
    if n == 8:
        assert g == [5040, 147518, 416724, 85680]
    for p in (8*n+128, 16*n+256, 32*n+512):
        if certify(g, p):
            break
    else:
        print("Unresolved (not a counterexample):", n, "G ascending:", g, flush=True)
        break
    d = len(g)-1
    assert d == (n-2)//2
    max_p = max(max_p, p)
    last = n
    if n in (8, 80, 81) or n % 32 == 0:
        print("n, deg Q, V(-inf), V(0):", n, d, d, 0, flush=True)
    if monotonic()-start > 180:
        break
if last is not None and last >= 81:
    print("Certified every n=81 through", last,
          "inclusive: deg G = deg Q = V(-inf) = (n-2)//2; V(0)=0.")
print("Maximum precision used:", max_p, "bits; elapsed:", round(monotonic()-start, 1))
```
