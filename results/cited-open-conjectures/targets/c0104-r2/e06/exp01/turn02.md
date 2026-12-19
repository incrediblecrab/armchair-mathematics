```python
from fractions import Fraction as F
from itertools import permutations, combinations
from functools import cache
import sympy as sp
import numpy as np

# At U=V=1, log P_(N+s)(1;U/N,V/N) = (N+s-1) log(2+s/N).
# Constant and affine terms in s cancel on dividing by the diagonal product.
def logterm(s, k):
    return (F((-1)**k * s**(k+1), (k+1)*2**(k+1))
            + F((-1)**(k+1) * (s-1)*s**k, k*2**k))

jet = [F(0)]*8
parity = [[F(0)]*2 for _ in range(2)]
for p in permutations(range(4)):
    inv = sum(p[i] > p[j] for i in range(4) for j in range(i+1, 4)) % 2
    g = [0] + [sum(logterm(i+p[i], k)-logterm(2*i, k) for i in range(4))
               for k in range(1, 8)]
    v = [F(1)]
    for k in range(1, 8):
        v.append(sum(j*g[j]*v[k-j] for j in range(1, k+1))/k)
    for k in range(8):
        jet[k] += (-1)**inv*v[k]
    for k in range(2):
        parity[inv][k] += v[k]
print("Pointwise determinant/diagonal coefficients at N^0 through N^-7:",
      *jet, flush=True)
print("Pointwise E/T, O/T through N^-1:", parity)

# Transfer the first two nonzero terms to the balanced coefficient.
# U=exp(c+d), V=exp(c-d); y=2h/n-1 becomes uniform on [-1,1].
c, d, y = sp.symbols("c d y")
z = sp.exp(c)*(sp.cosh(d) + y*sp.sinh(d))
phase = 4*sp.log(1+z)-2*c
def derivative(expr, i, j):
    return sp.diff(expr, c, i, d, j).subs({c: 0, d: 0})
def avg(expr):
    return sp.integrate(expr, (y, -1, 1))/2

Hc, Hd = [avg(derivative(phase, i, j)) for i, j in [(2,0), (0,2)]]
Cccc, Ccdd = [avg(derivative(phase, i, j)) for i, j in [(3,0), (1,2)]]
# Along d=0 obtain the O(1) diagonal log-prefactor directly by summing
# (N+s-1) log(1+(1+s/N) exp(c)), s=0,2,4,6.
pref = 8*sp.log(1+sp.exp(c)) + 12*sp.exp(c)/(1+sp.exp(c))
Rc = derivative(pref, 1, 0)
A = 12*(1-1/((1+sp.exp(c+d))*(1+sp.exp(c-d))))**6
A0, Ac, Acc, Add = [derivative(A, i, j) for i,j in [(0,0),(1,0),(2,0),(0,2)]]
assert A0 == jet[6] and all(x == 0 for x in jet[:6])
# Gaussian contraction for a ratio of two Cauchy integrals; odd d derivatives vanish.
transfer = -(Acc/Hc + Add/Hd)/2 + Ac/Hc*((Cccc/Hc + Ccdd/Hd)/2 - Rc)
print("Hcc,Hdd,Sccc,Scdd,Rc:", Hc, Hd, Cccc, Ccdd, Rc)
print("Leading limit, pointwise relative correction, extraction correction, total:",
      A0, jet[7]/A0, transfer/A0, (jet[7]+transfer)/A0, flush=True)

def extract(N):
    unit = np.zeros((N+1, N+1), dtype=object)
    unit[0, 0] = 1

    def append(A, n):
        for h in range(1, n):
            B = A.copy()
            B[1:, :] += h*A[:-1, :]
            B[:, 1:] += (n-h)*A[:, :-1]
            A = B
        return A

    @cache
    def single(s):
        return append(unit, N+s)

    def pair(s, t):
        return append(single(s), N+t)

    E = O = 0
    for j,k in combinations(range(4), 2):
        l,m = sorted(set(range(4)) - {j,k})
        left = [pair(j, k+1), pair(k, j+1)]
        right = [pair(l+2, m+3)[::-1, ::-1], pair(m+2, l+3)[::-1, ::-1]]
        for u,v in ((0,0),(0,1),(1,0),(1,1)):
            val = int(np.sum(left[u]*right[v]))
            if (j+k-1+u+v) % 2:
                O += val
            else:
                E += val
            if (j,k,u,v) == (0,1,0,0):
                T = val
    return E,O,T

for N in (3, 160):
    E,O,T = extract(N)
    R = F(N**6*(E-O), T)
    L = F(2187, 1024)
    if N == 3:
        assert (E,O,T) == (11225491288,11225491048,1388348528)
    print("N, floor(10^9 R), floor(10^9 E/T), floor(10^9 O/T):",
          N, (10**9*R)//1, 10**9*E//T, 10**9*O//T)
    print("floor(10^6 * 2N(R-L)/(R+L)):", (10**6*2*N*(R-L)/(R+L))//1)
    if E <= O:
        print("rows, columns, exponents, signed coefficient:",
              (0,1,2,3), tuple(range(N,N+4)), (2*N+12,N,N), E-O)
    print(flush=True)
```
