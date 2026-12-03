```python
from math import comb
from fractions import Fraction
from functools import cache
from collections import Counter

# Couple the disjoint-set transitions from two inputs differing by one swap
# by applying that same transposition to the sampled output.
for a, x in [(5, 2), (7, 2), (8, 3)]:
    for h in range(1, x + 1):
        H = (1 << h) - 1
        swap = 1 | (1 << h)
        HH = H ^ swap
        for j in range(x + 1):
            js = [J for J in range(1 << a) if not J & H and J.bit_count() == j]
            coupled = [J ^ swap if J & swap else J for J in js]
            assert set(coupled) == {J for J in range(1 << a)
                                    if not J & HH and J.bit_count() == j}
            assert Fraction(sum(J != JJ for J, JJ in zip(js, coupled)), len(js)) == Fraction(j, a-h)
print("Actual-set swap couplings: exact mismatch probability j/(a-h).", flush=True)

@cache
def row(t, j):
    a = t + 2*j
    return sum(comb(a, i) for i in range(j+1)), comb(a-1, j)

stats = Counter()
first = first_tie = None
for m in range(4, 88):
    for p in range(2, 180-2*m-2):
        for q in range(2, 180-2*m-p):
            n = p+q+2*m+1
            X = [row(p, i) for i in range(m+1)]
            Y = [row(q, j) for j in range(m+2)]
            P = [2*X[i][0]*Y[m-i][0] for i in range(m+1)]
            M = max(P)
            tied = P.count(M) > 1
            stats["rectangles"] += m+1
            stats["rectangles_at_tied_M"] += (m+1)*tied
            for x, Px in enumerate(P):
                k = m+1-x
                a,b = p+2*x,q+2*k-1
                gap = b*x-a*k
                if gap <= 0:
                    continue
                W,C = X[x]
                D = Y[k][1]
                if W*D*gap < a*b*(M+1-Px):
                    continue
                r = k*D//b
                L = 2*Y[k-1][0]-r
                cnt = C*a//(a-x)
                E = 0
                h = x
                while b*h > a*k:
                    E += D*(cnt*h//a)-r*cnt
                    cnt = cnt*h//(a-h+1)
                    h -= 1
                if Px+E <= M:
                    continue
                stats["rankwise_survivors"] += 1
                stats["survivors_at_tied_M"] += tied
                N,F = a*(W-C),(a+p)*W
                if N*(b-k) <= F*k:
                    stats["survivors_exact_second_star"] += 1
                    joint = Px
                else:
                    stats["survivors_adjacent_certificate"] += 1
                    assert (P[x-1]-W*L)*(F+N) >= W*D*N
                    joint = W*L+W*D*N//(F+N)
                assert joint <= M
                key = (n,2*m+1,p,q,x,k)
                item = (key, W*L,W*r,Px+E-M,joint,M,str(Fraction(N,F)),str(Fraction(k,b-k)))
                if first is None or key < first[0]:
                    first = item
                if tied and (first_tie is None or key < first_tie[0]):
                    first_tie = item
print("All ordered p,q>=2, odd slack>=9, n<=180:", dict(stats))
print("Min-n survivor: ((n,s,p,q,x,k),bulk,second-star boundary,rankwise excess,joint bound,M,T,z)", first)
print("Min-n survivor at a product tie:", first_tie)
```
