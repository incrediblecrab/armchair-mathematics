```python
from collections import Counter

# Standalone final projection: no rank, h, minimum order, leaf budget,
# hub-layer packing, or Delta <= N-L+3. Use only Delta <= N.
# Replace sqrt(3) in the edge lower bound by a rational from below:
# R >= [a*Delta*N/(b*(Delta+3)) + 2*u/3]/sqrt(Delta) + s/2.
coeffs = [(5, 3), (12, 7), (19, 11), (71, 41), (265, 153)]
assert all(a*a < 3*b*b for a,b in coeffs)

counts = Counter()
first = {}
for L in range(2, 45):
    for N in range(max(3,L), 8*L):
        B = 5*N - 2*L
        A = (N-L)**2 * B
        for D in range(3, N+1):
            H = D*L**3
            def packs(q):
                e = 4*q*D*B - A-H
                return e > 0 and e*e > 4*A*H
            if not packs(2*L):
                continue
            for u in (1,2,3):
                for s in (0,1):
                    q = min(2*L, N-D+2+u+s)
                    if not packs(q):
                        continue
                    counts["packed"] += 1
                    for a,b in coeffs:
                        x = 6*a*D*N + 4*b*u*(D+3)
                        y = 3*b*(D+3)*(q-s)
                        if x*x < D*y*y:
                            counts[a,b] += 1
                            first.setdefault((a,b),(L,N,D,u,s,q))
print("packed tuples:", counts["packed"])
print("rational lower bound for sqrt(3), survivors, first:",
      [(p, counts[p], first.get(p)) for p in coeffs])
```
