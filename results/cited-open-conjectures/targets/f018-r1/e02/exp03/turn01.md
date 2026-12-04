```python
from math import comb
from fractions import Fraction
import numpy as np

def grid(n):
    return sorted({1, n//4, n//2, 3*n//4, n-1})

def test(a, b, c, d):
    nx, ny, nz, nw = a+b, a+b+c+d, a+b+d, a+c
    C = [[comb(n, i) for i in range(n+1)] for n in range(ny+1)]
    def pascal(n):
        return np.array([C[k] + [0]*(n-k) for k in range(n+1)], dtype=object)
    Pz, Pw = pascal(nz), pascal(nw)
    best = least = None
    tested = negative = equal = 0

    for X in grid(nx):
        for Y in grid(ny):
            G = [[0]*(nw+1) for _ in range(nz+1)]
            for k in range(max(0, X-b), min(a, X)+1):
                # k of the a copies and X-k of the b copies have bit 16.
                # If bit 25 is selected, the free moving bits on a copy
                # are both, only 24, only 15, or neither, respectively.
                both, onlyw, onlyz, neither = k, a-k+c, X-k+d, b-X+k
                choices = C[a][k]*C[b][X-k]
                for i in range(max(0, Y-onlyw-onlyz-neither), min(both, Y)+1):
                    r = Y-i
                    ci = choices*C[both][i]
                    for j in range(max(0, r-onlyz-neither), min(onlyw, r)+1):
                        s = r-j
                        cij = ci*C[onlyw][j]
                        for l in range(max(0, s-neither), min(onlyz, s)+1):
                            G[i+l][i+j] += cij*C[onlyz][l]*C[neither][s-l]
            assert sum(map(sum, G)) == C[nx][X]*C[ny][Y]
            H = (Pz.T @ np.array(G, dtype=object) @ Pw).tolist()
            for Z in range(1, nz):
                for W in range(1, nw):
                    L, M, R = H[Z-1][W+1], H[Z][W], H[Z+1][W-1]
                    den = L*R
                    if not den:
                        continue
                    num = M*M
                    tested += 1
                    negative += num < den
                    equal += num == den
                    minratio = best is None or num*best[1] < best[0]*den
                    mindiff = least is None or num-den < least[0]
                    if minratio or mindiff:
                        # With (A,B,C,D)=(16,15,25,24), Ptolemy gives the
                        # bit monomials x=1/B, y=1/(BD), z=AC, w=C.
                        # The four prefactors are B/(AC), BD/(AC), B/C, D/C.
                        center = (Z-a-b, a+b+c-X-Y, Z+W-ny, b+d-Y)
                        rec = ((X,Y), (Z,W), center, (L,M,R))
                        if minratio:
                            best = (num, den, rec)
                        if mindiff:
                            least = (num-den, rec)
    print("powers", (a,b,c,d), "source grids", grid(nx), grid(ny),
          "LR>0", tested, "negative", negative, "equal", equal)
    print("min M^2/LR", Fraction(best[0],best[1]), best[2])
    print("min M^2-LR", *least, flush=True)

for m in (4,8,12):
    for c,d in ((m+1,2*m-1), (2*m-1,m+1)):
        test(m,2*m,c,d)
```
