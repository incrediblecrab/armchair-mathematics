```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, prod

def binom_factor(v, r, inverse=False):
    if inverse:
        for i in range(r, len(v)):
            v[i] += v[i-r]
    else:
        for i in range(len(v)-1, r-1, -1):
            v[i] -= v[i-r]

def qint_ratio(v, num, den):
    powers = Counter(num)
    powers.subtract(den)
    powers[1] += len(den) - len(num)
    for r, p in powers.items():
        for _ in range(abs(p)):
            binom_factor(v, r, p < 0)

def cell_product(a, b, D):
    L = [1] + [0]*D
    for row, width in enumerate((a, b)):
        for j in range(1, width+1):
            r = width-j + 2*(1 + int(row == 0 and j <= b))
            binom_factor(L, r)
            binom_factor(L, 1, True)
    return L

def LS(e, a, b, L):
    g = a-b
    out = [0]*len(L)
    for j in range(max(0, e-g), min(b, e, len(L)-1)+1):
        i = e-j
        v = L[:len(L)-j]
        qint_ratio(v, (i+1, g-i+1, j+1, b-j+1, g+j+3, a-i+3),
                      (g+1, b+1, a+3, g-i+j+3, g-i+j+1))
        for t, u in enumerate(v, j):
            out[t] += u
    return out

# Independent extraction from the reproducing kernel of (2.1).
# At t=q^2 the ordinary Schur Cauchy identity gives, for [s_shape(X)],
# s_shape(1,q,z,qz) when the two auxiliary variables are (1,z).
def kernel_component(shape, n, b, D):
    l, m, p = shape
    rows = [[0]*(D+1) for _ in range(b+1)]
    # Branch off the letters qz and z. The remaining two-letter
    # tableau polynomial of shape (u,v) is q^v [u-v+1].
    for A, B, F in product(range(m, l+1), range(p, m+1), range(p+1)):
        last = n-A-B-F
        for u in range(B, A+1):
            for v in range(F, B+1):
                j = n-u-v
                if j <= b:
                    for t in range(last+v, min(D, last+u)+1):
                        rows[j][t] += 1
    # Expand in P_(n-i,i)(1,z). By the determinant shift and Lemma 3.6
    # its z^j entry is [j-i+1][n-i-j+1]/[n-2i+1] for i<=j<=b.
    for i in range(b):
        for j in range(i+1, b+1):
            term = rows[i].copy()
            qint_ratio(term, (j-i+1, n-i-j+1), (n-2*i+1,))
            rows[j] = [x-y for x, y in zip(rows[j], term)]
    return rows[b]

scale = 10**9
x = Fraction(1, 14)
alpha_hi = prod((1-x**j)**2 for j in range(2, 15))/((1-x)*(1-x*x))
alpha_lo = alpha_hi*(1-2*x**15/(1-x))
print("Limiting floors of 10^9*(U,V,W)/binom(14N-1,N), lower/upper:",
      [(int(scale*f*alpha_lo), int(scale*f*alpha_hi)) for f in (1, 1+x, x)])

for N in [*range(2, 13), 16, 32, 64, 128, 256, 512]:
    a, b, h = 10*N, 3*N, 3*N
    H = (109*N*N+25*N)//2
    full = N <= 12
    D = H if full else 2*N+2
    L = cell_product(a, b, D)
    U, M, T = (LS(e, a, b, L) for e in (N, N-1, N-2))
    V = [u+v for u,v in zip(M, [0]+M)]
    W = [0]+T[:-1]
    C = [0]*h + [u-v+w for u,v,w in zip(U,V,W)]
    for d in range(5*N+1):
        t = d-4*N
        expected = (L[t] if t >= 0 else 0) - (L[t-N-1] if t >= N+1 else 0)
        assert C[d] == expected, (N,d,C[d],expected)
    assert C[4*N-1:4*N+2] == [0,1,13*N]
    if full:
        assert not any(C[H+1:])
        assert C[:H+1] == C[H::-1]
    if N <= 4:
        f = kernel_component((6*N,6*N,N), a+b, b, H)
        norm = kernel_component((a,b,0), a+b, b, H)
        assert norm[0] == 1
        # The kernel component is [s_shape]P_mu / ||P_mu||^2.
        # The leading Schur coefficient of P_mu is 1, so norm removes
        # the kernel normalization without invoking a norm formula.
        for d in range(H+1):
            assert sum(C[d-i]*norm[i]-L[d-i]*f[i] for i in range(d+1)) == 0, (N,d)
    if full:
        pos = [i for i in range(H+1) if C[i] > 0]
        neg = [i for i in range(H+1) if C[i] < 0]
        print("FULL N,H,positive range/count,zero count,first negative:",
              N,H,(pos[0],pos[-1],len(pos)),H+1-len(pos)-len(neg),
              (neg[0],C[neg[0]]) if neg else None)
    if N in (2,8,32):
        print("EXACT N,d,U,V,W,margin:",N,4*N,U[N],V[N],W[N],C[4*N])
    if N in (2,4,8,16,32,64,128,256,512):
        B = comb(14*N-1,N)
        print("TREND N,scaled floors:", N, [scale*y//B for y in (U[N],V[N],W[N])])
print("All window identities passed; independent kernel checks covered all degrees for N=2,3,4.")
```
