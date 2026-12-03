```python
from math import comb, factorial, isqrt
from sympy import integer_nthroot

D = 301
B, W = [], []
for m in range(D):
    c = [comb(m, i) for i in range(m + 1)]
    B.append([v*v for v in c])
    W.append([(c[i] - (c[i-1] if i else 0))**2 for i in range(m//2 + 1)])

U = [[1] + [0]*D, [1]*(D+1)]
for j in range(1, 45):
    p, a = U[-2:]
    b = []
    for m in range(len(a)-1):
        # Multiply [z^m] of the Toda identity by (m!)^2.
        # Pair i and m+1-i on the derivative side to give W[m][i].
        rhs = sum(w*a[i]*a[m+1-i] for i, w in enumerate(W[m]))
        b.append(rhs - sum(B[m][i]*p[i]*b[m-i] for i in range(1, m+1)))
    assert all(b[m] == factorial(m) for m in range(j+2))
    U.append(b)
assert all(x == comb(2*m, m)//(m+1) for m, x in enumerate(U[2]))
assert [U[k][6]-U[k-1][6] for k in range(1, 7)] == [1,131,381,181,25,1]

def window(n):
    q = 10**12
    s = isqrt(n*q*q)
    r = int(integer_nthroot(n*q**6, 6)[0])
    ceilq = lambda x: -((-x)//q)
    lo = ceilq(2*s - 4*(r+1))
    hi = (2*s + 3*r)//q
    assert lo == ceilq(2*(s+1) - 4*r)
    assert hi == (2*(s+1) + 3*(r+1))//q
    return lo, hi

def L(a):
    return [y*y-x*z for x,y,z in zip(a,a[1:],a[2:])]

signs = [[0,0,0] for _ in range(6)]  # negative, zero, positive
least = [None]*6
first = None
for n in range(100, 257):
    lo, hi = window(n)
    assert 1 <= lo-5 <= hi+5 < len(U)
    start = lo-5
    initial = [U[k][n]-U[k-1][n] for k in range(start, hi+6)]
    assert min(initial) > 0
    a = initial
    row_margins = []
    for t in range(1, 6):
        b = L(a)
        row_min = None
        for k in range(lo, hi+1):
            i = k-(start+t)
            v, sq = b[i], a[i+1]**2
            signs[t][1+(v>0)-(v<0)] += 1
            if sq:
                ppm = 10**6*v//sq
                row_min = ppm if row_min is None else min(row_min, ppm)
                old = least[t]
                if old is None or v*old[1] < old[0]*sq:
                    least[t] = (v, sq, n, k)
            if t == 2:
                A,B1,C,E,F = initial[k-start-2:k-start+3]
                det = C*(C*C-B1*E)-B1*(E*C-B1*F)+A*(E*E-C*F)
                assert v == C*det
            if v < 0 and (first is None or (t,n,k) < first[:3]):
                first = (t,n,k,initial[k-start-t:k-start+t+1])
        row_margins.append(row_min)
        a = b
    if n in (100, 150, 200, 256):
        print("n, inclusive window, minimum floor(10^6 * (La)_k/a_k^2) at depths 1..5:",
              n, (lo,hi), row_margins)

for t in range(1, 6):
    v,sq,n,k = least[t]
    print("depth, [negative,zero,positive], least relative margin (floor ppm), location:",
          t, signs[t], 10**6*v//sq, (n,k))
if first is not None:
    t,n,k,a = first
    print("Witness (depth,n,k):", (t,n,k))
    print("Exact initial counts, starting at k =", k-t, ":", a)
    for h in range(1,t+1):
        a = L(a)
        print("Triangle level", h, "signs:", [(v>0)-(v<0) for v in a])
```
