```python
from math import comb
from itertools import accumulate

P, A, BMAX = 16, 16, 18
rows = [list(accumulate(comb(m, k) for k in range(m + 1)))
        for m in range(P + 2*max(A, BMAX) + 5)]

def L(m, k):
    return 0 if k < 0 else rows[m][min(k, m)]

def direct(p, q, a, b, d):
    x, y = p + 2*a, q + 2*b
    def exc(i, j):
        return (i == 2 and j > 0) or (i > 0 and j == d)
    ans = 0
    for i in range(3):
        for j in range(d + 1):
            h = 2 if exc(i, j) else 0 if exc(2-i, d-j) else 1
            ans += (comb(2, i)*comb(d, j)*L(x, a+h-1)
                    *L(y-2-d, b+h-1-i-j))
    return ans

tested = above2 = aboveboth = 0
first = closest = None
for p in range(1, P+1):
    for a in range(A+1):
        x = p+2*a
        u, v, w = [L(x, a+i) for i in (-1, 0, 1)]
        A1, A2 = L(x+2, a+1), L(x+4, a+2)
        assert A1 == w+2*v+u
        assert A1*(w+u-2*v) <= w*(A2-4*A1)
        for q in range(1, P+1):
            for b in range(2, BMAX+1):
                t, r = b-1, q+2*b-2
                T2 = A1*L(r, t)
                T4 = A2*L(r-2, t-1)
                k, z = comb(r-2, t), comb(r-2, t-1)
                for d in range(2, b+1):
                    G = (2*w+v)*L(r-d, t+1-d) - (u+2*v)*L(r-d, t-d)
                    H = (w+2*v)*L(r-d, t) - (v+2*u)*L(r-d, t-1)
                    delta = G-H
                    F = T2+delta
                    if p <= 4 and q <= 4 and a <= 4 and b <= 7:
                        assert F == direct(p, q, a, b, d)
                    if d == 2:
                        assert delta == ((w+u-2*v)*L(r-2, t-2)
                                         - (w+2*u)*(k-z) - 2*(v-u)*k)
                        assert A1*(delta+2*(v-u)*k) <= w*(T4-T2)
                    else:
                        assert (r-d+1)*G <= (t+2-d)*prevG
                        assert (r-d+1)*H >= (r-t-d+1)*prevH
                    prevG, prevH = G, H
                    tested += 1
                    above2 += F > T2
                    aboveboth += F >= max(T2,T4)
                    rec = (p,q,a,b,d,F,T2,T4)
                    if F > T2 and min(p,q) >= 2 and first is None:
                        assert F == direct(p,q,a,b,d)
                        first = rec
                    gap = F-max(T2,T4)
                    if closest is None or gap > closest[0]:
                        closest = (gap,rec)
print("tested, strictly above two-coordinate product, at least best of two/four:", tested,above2,aboveboth)
print("first local gain with p,q>=2 (p,q,a,b,d,F,T2,T4):", first)
print("largest difference from best of the two products:", closest)
```
