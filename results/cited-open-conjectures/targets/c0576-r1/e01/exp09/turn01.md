```python
from math import comb
from collections import Counter

def signs(q, a, B, b, t, s):
    # D = a*alpha - sum_P h_P*x_P - sum_L c_L*x_L.
    # Blow up the dual points first, then the strict transforms of the lines.
    K = q*q + q + 1
    V = a**3 - B**3 - q*K*b**3
    X = comb(a-1, 3) - comb(B, 3) - q*K*comb(b, 3)
    for count, c, H in ((q*q*K, t, (q+1)*b), (q, s, B+q*b)):
        # H = sum of heights at the q+1 blown-up points on the dual line.
        # Its strict transform has normal bundle O(-q) + O(-q).
        V -= count * (3*c*c*(a-H) - 2*q*c**3*(-1))
        # By Serre duality X = chi(K+D). The line imposes jets of
        # orders 0,...,c-2; order j contributes (j+1)(a-H+2q-1+j*q).
        X -= count * (comb(c, 2)*(a-H+2*q-1) + 2*q*comb(c, 3))
    return V, X

for q in (4, 8, 16):
    counts = Counter()
    bestX, bestV, by_t = None, None, {}
    for s in range(1, 9):
        for B in range(q*s//2, q*s):
            for t in range(13):
                for db in range(6):
                    b = q*t + max(t, s) + db
                    for da in range(5):
                        a = q*b + max(b-q*t, B) + da
                        V, X = signs(q, a, B, b, t, s)
                        p = (a, B, b, t, s)
                        counts["tested"] += 1
                        counts["big"] += V > 0
                        counts["counterexamples"] += V > 0 and X < 0
                        if bestV is None or (V, p, X) < bestV:
                            bestV = (V, p, X)
                        if V > 0:
                            row = (X, p, V)
                            if bestX is None or row < bestX:
                                bestX = row
                            if t not in by_t or row < by_t[t]:
                                by_t[t] = row
    print("q =", q, dict(counts), "tuple order (a,B,b,t,s)")
    print("min (V,tuple,X):", bestV, "min big (X,tuple,V):", bestX)
    print("min big X for t=0,...,12:", [by_t[t][0] for t in sorted(by_t)])
```
