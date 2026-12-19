```python
from math import comb, factorial
from fractions import Fraction
from itertools import groupby

N = 129
L = 2*N - 1
C = [[comb(s, i) for i in range(s+1)] for s in range(L+1)]
B = [[c*c for c in row] for row in C]
H = [[c*(c - (row[i-1] if i else 0)) for i, c in enumerate(row)] for row in C]

# For y=tv, Gessel's determinant T_k(y) is also the determinant of
# [partial_t^i partial_v^j T_1(tv)] for 0 <= i,j < k.
# Shifting its last row and column and applying Desnanot-Jacobi gives
# T_{k-1} T_{k+1} = T_k (y T_k')' - y (T_k')^2.
# Extract in the basis y^s/(s!)^2, so the recurrence is entirely integral.
U = [[1] + [0]*L, [1]*(L+1)]
for k in range(1, N):
    prev, cur = U[-2:]
    nxt = []
    for s in range(len(cur)-1):
        h, b = H[s], B[s]
        rhs = sum(h[i]*cur[i]*cur[s+1-i] for i in range(s+1))
        nxt.append(rhs - sum(b[i]*prev[i]*nxt[s-i] for i in range(1, s+1)))
    U.append(nxt)

A = [[1]] + [[0] + [U[k][s]-U[k-1][s] for k in range(1, s+1)]
             for s in range(1, N+1)]
assert all(sum(a) == factorial(s) and all(v > 0 for v in a[1:])
           for s, a in enumerate(A))
assert all(U[2][s] == comb(2*s, s)//(s+1) for s in range(N+1))
assert A[10] == [0,1,16795,569794,1604098,1100902,296326,38281,2521,81,1]

G = [[(s+1)*U[k][s] - U[k][s+1] for k in range(s+1)] for s in range(N)]
for s, g in enumerate(G):
    assert all(0 <= v <= min((s+1)*A[s][k], A[s+1][k+1]) for k,v in enumerate(g))
ks = {}
for s in range(64, 128):
    ks[s] = min(range(1, s+1), key=lambda k:
                Fraction(abs(2*G[s][k] - (s+1)*A[s][k]), (s+1)*A[s][k]))
print("shoulders (first s, last s, k):")
for k, group in groupby(ks, key=ks.get):
    sizes = list(group)
    print(sizes[0], sizes[-1], k)

def conv(a, b, d):
    return sum(a[i]*b[d-i] for i in range(max(0, d-len(b)+1), min(d+1, len(a))))

tests = []
for m in range(64, 109):
    delete = [0] + G[m-1]
    keep = [a-b for a,b in zip(A[m], delete)]
    for gap in (1, 5, 11, 19):
        n = m + gap
        rise = G[n]
        stay = [(n+1)*a-b for a,b in zip(A[n], rise)]
        for e in range(-3, 4):
            d = ks[m] + ks[n] + e
            R = conv(A[m], A[n], d)
            D = conv(A[m-1], A[n+1], d) - R
            O = conv(keep, rise, d) + conv(delete, stay, d)
            I = conv(keep, rise, d-1) + conv(delete, stay, d+1)
            assert m*D == (gap+1)*R + I-O
            # Remaining distance to failure and fraction of the allowed loss consumed.
            margin = Fraction(m*D, (n+1)*R)
            loss_share = Fraction(O-I, (gap+1)*R)
            tests.append((m,n,d,e,D,margin,loss_share))
            if D < 0:
                print("COUNTEREXAMPLE m n d R D O I:", m,n,d,R,D,O,I)

scale = 10**12
def floor12(f):
    return scale*f.numerator//f.denominator

for gap in (1,5,11,19):
    tt = [t for t in tests if t[1]-t[0] == gap]
    close = min(tt, key=lambda t:t[5])
    loss = max(tt, key=lambda t:t[6])
    print("gap, tests, D>0, D=0, net outflows:", gap, len(tt),
          sum(t[4]>0 for t in tt), sum(t[4]==0 for t in tt), sum(t[6]>0 for t in tt))
    print("  closest (m,n,d,e), floor(1e12*margin):", close[:4], floor12(close[5]))
    print("  max loss share (m,n,d,e), floor(1e12*share):", loss[:4], floor12(loss[6]))
t = min(tests, key=lambda t:t[5])
m,n,d,e,D = t[:5]
print("closest overall (m,n,d,e), D:", t[:4], D)
for s in (m,n):
    k = ks[s]
    print("s, k, floor(1e12*p_up), floor(1e12*p_delete_down):", s, k,
          floor12(Fraction(G[s][k], (s+1)*A[s][k])),
          floor12(Fraction(G[s-1][k-1], A[s][k])))
```
