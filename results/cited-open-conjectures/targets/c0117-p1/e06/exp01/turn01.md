```python
from math import comb, factorial
from time import monotonic
from sympy.external.gmpy import MPZ

start = monotonic()
N = 257
fac = [factorial(n) for n in range(N + 1)]
B = [[comb(n, k)**2 for k in range(n + 1)] for n in range(N + 1)]
P = [[0] * (n + 1) for n in range(N + 1)]
prev = [1] + [0] * N

def exact(num, den):
    q, r = divmod(num, den)
    assert r == 0
    return q

# Bornemann (35), scaled by h[j] = 4**j * (j!)**2 * a[j].
for l in range(1, N + 1):
    h = [0] * (N + 1)
    c = fac.copy()
    for j in range(l + 1, N + 1):
        if j == l + 1:
            h[j] = j
        else:
            t = sum(m * (3*(j-1-m) + 1) * B[j][m] * h[m] * h[j-m]
                    for m in range(l + 1, j - l))
            h[j] = exact(2*t - (4*j-6)*j*j*h[j-1], j*((j-1)**2-l*l))
        c[j] = exact(j*j*c[j-1] - sum(B[j][m]*h[m]*c[j-m]
                     for m in range(l + 1, j + 1)), j)
    for n in range(l, N + 1):
        P[n][l] = c[n] - prev[n]
    prev = c

assert P[5] == [0, 1, 41, 61, 16, 1]
assert all(sum(P[s]) == fac[s] and min(P[s][1:]) > 0 for s in range(1, N+1))
U = [None]
for s in range(1, N):
    row, v = [], 0
    for d in range(s + 1):
        v += (s+1)*P[s][d] - P[s+1][d]
        row.append(v)
    assert v == P[s+1][s+1] and all(0 <= u <= (s+1)*p for u,p in zip(row,P[s]))
    U.append(row)

def coeff(p, q, d):
    return sum(p[i]*q[d-i] for i in range(max(0,d-len(q)+1), min(d+1,len(p))))

def sweep():
    pairs = degrees = 0
    neg = [0, 0, 0]
    badpairs = [0, 0, 0]
    maxgap = [0, 0, 0]
    labels = ["J", "(b-a)PP-J", "full target"]
    for lo in range(1, N, 16):
        hi = min(lo + 15, N - 1)
        # Each signed coefficient has absolute value <= (hi+1)*(hi!)**2.
        w = ((2*(hi+1)*fac[hi]**2).bit_length() + 7)//8
        bits = 8*w
        def pack(row):
            return MPZ(int.from_bytes(b"".join(v.to_bytes(w,"little") for v in row), "little"))
        A = [None] + [pack(P[s]) for s in range(1,hi+1)]
        V = [None] + [pack(U[s]) for s in range(1,hi+1)]
        guard = int.from_bytes((bytes(w-1) + b"\x80")*(2*hi+2), "little")
        for b in range(lo, hi+1):
            if monotonic()-start > 245:
                print("TIME CHECKPOINT; last complete b =", b-1)
                return
            for a in range(1,b):
                pp = int(A[a]*A[b])
                j = int(A[a]*V[b] - V[a]*A[b])
                k = (b-a)*pp - j
                full = k + (j << bits)
                pairs += 1
                degrees += a+b-1
                for i, val in enumerate((j,k,full)):
                    # Bias each digit by half the radix; an unset guard bit means negative.
                    bad = guard & ~(guard + val)
                    if not bad:
                        continue
                    if not badpairs[i]:
                        d = ((bad & -bad).bit_length()-1)//bits
                        print("first negative", labels[i], "a,b,d =", a,b,d)
                        for e in (d,d+1):
                            jj = coeff(P[a],U[b],e)-coeff(U[a],P[b],e)
                            kk = (b-a)*coeff(P[a],P[b],e)-jj
                            lhs, rhs = coeff(P[a],P[b+1],e), coeff(P[a+1],P[b],e)
                            print("degree, J, upper slack, lhs, rhs, full difference:",
                                  e,jj,kk,lhs,rhs,lhs-rhs)
                    neg[i] += bad.bit_count()
                    badpairs[i] += 1
                    maxgap[i] = max(maxgap[i], b-a)
            if b in (4,16,32,64,96,128,160,192,224,256) or monotonic()-start > 240:
                print("through b =", b, "pairs =", pairs, "bound degrees =", degrees,
                      "negative coefficients =", neg, "affected pairs =", badpairs,
                      "largest failing gaps =", maxgap, flush=True)

sweep()
```
