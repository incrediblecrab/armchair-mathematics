```python
from fractions import Fraction as F
from functools import cache
from math import comb, factorial, prod
from sympy import Matrix

ranks = (18, 24, 32)
K = 8

def mul(a, b):
    out = [0] * (K + 1)
    for i, u in enumerate(a):
        if u:
            for j in range(K + 1 - i):
                if b[j]:
                    out[i+j] += u * b[j]
    return out

def layers(t):
    R = max(ranks)
    c = [0] + [prod(h + (n-h)*t for h in range(1, n))
               for n in range(1, K+3)]

    @cache
    def B(i, j, d):
        if not i or not j:
            return int(i == j == d == 0)
        if abs(i-j) > d or (i+j-d) % 2 or d > i+j-2:
            return 0
        # Choose the mixed block containing the first row-side label.
        return sum(comb(i-1, l-1) * comb(j, m) * c[l+m]
                   * B(i-l, j-m, d-(l+m-2))
                   for l in range(1, min(i, d+1)+1)
                   for m in range(1, min(j, d+2-l)+1))

    A = [[[0]*(K+1) for j in range(R)] for i in range(R)]
    for i in range(R):
        diag = factorial(i) * c[2]**i
        for j in range(max(0, i-K), min(R, i+K+1)):
            for d in range(abs(i-j), K+1, 2):
                A[i][j][d] = F(B(i, j, d), diag)
    B.cache_clear()

    det = [1] + [0]*K
    answer = {}
    for k in range(R):
        pivot = A[k][k]
        assert pivot[0] == 1
        det = mul(det, pivot)
        r = k+1
        if r in ranks or r == 6:
            # Divide the layer by (prod j!) * (1+t)^(D+q).
            for q in (3, 4):
                answer[r,q] = F(det[2*q], c[2]**q)
        for i in range(k+1, min(R, k+K+1)):
            ratio = A[i][k][:]
            for d in range(i-k, K+1):
                ratio[d] -= sum(pivot[h]*ratio[d-h]
                                for h in range(1, d-(i-k)+1) if pivot[h])
            for j in range(k+1, min(R, k+K-(i-k)+1)):
                term = mul(ratio, A[k][j])
                for d in range(i+j-2*k, K+1, 2):
                    A[i][j][d] -= term[d]
    return answer

def interpolate(xs, ys):
    dd = list(map(F, ys))
    newton = []
    for k in range(len(xs)):
        newton.append(dd[0])
        dd = [(dd[i+1]-dd[i])/(xs[i+k+1]-xs[i]) for i in range(len(dd)-1)]
    p = [newton[-1]]
    for k in range(len(xs)-2, -1, -1):
        p = ([newton[k] - xs[k]*p[0]]
             + [p[j-1]-xs[k]*p[j] for j in range(1, len(p))] + [p[-1]])
    return p

samples = [layers(t) for t in range(10)]
nodes = [F(t, (1+t)**2) for t in range(10)]

# Independent check: interpolate a determinant directly from (8.1),
# using its raw total-degree bound 30, not the Gaussian degree bound 15.
def direct6(x):
    P = [1] + [x*prod(x+h+3*(n-h) for h in range(1,n)) for n in range(1,11)]
    return int(Matrix(6, 6, lambda i,j: P[i+j]).det())

p6 = interpolate(list(range(31)), [direct6(x) for x in range(31)])
assert not any(p6[16:])
for q in (3, 4):
    assert p6[15-q] == samples[3][6,q] * prod(map(factorial,range(6))) * 4**(15+q)

for r in ranks:
    D = comb(r, 2)
    G = prod(map(factorial, range(r)))
    # At t=0, H_r/G is the product of the r rising factorials.
    end = [1]+[0]*4
    for j in range(r):
        for h in range(j):
            for q in range(4, 0, -1):
                end[q] += h*end[q-1]
    for q in (3, 4):
        L = D+q
        N = 2*q+1
        gamma = interpolate(nodes[:N], [s[r,q] for s in samples[:N]])
        assert all(sum(g*y**h for h,g in enumerate(gamma)) == s[r,q]
                   for y,s in zip(nodes[N:], samples[N:]))
        assert gamma[0] == end[q]
        # Restore the full layer in the ordinary a,b monomial basis.
        coeff = [G*sum(g*comb(L-2*h, p-h) for h,g in enumerate(gamma)
                       if 0 <= p-h <= L-2*h) for p in range(L+1)]
        assert all(v.denominator == 1 for v in coeff) and coeff == coeff[::-1]
        neg = [p for p,v in enumerate(coeff) if v < 0]
        print("r,q,x-degree,shape-degree:", r,q,D-q,L)
        print("positive,zero,negative:", sum(v>0 for v in coeff), coeff.count(0),len(neg))
        print("min/G, first minimizing p, [b^1]/G:", min(coeff)/G,coeff.index(min(coeff)),coeff[1]/G)
        print("strictly increasing to middle:", all(coeff[p-1]<coeff[p] for p in range(1,L//2+1)))
        print("gamma/G convention (layer/G = sum gamma[h]*(ab)^h*(a+b)^(L-2h)):",
              " ".join(map(str,gamma)))
        if neg:
            p = neg[0]
            print("CANDIDATE I=J=range(r), (x,a,b) exponents and coefficient:",
                  (D-q,L-p,p), int(coeff[p]))
```
