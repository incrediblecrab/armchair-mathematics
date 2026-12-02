```python
from math import factorial, prod
from sympy import Poly, ZZ, symbols

t = symbols("t")
one = Poly(1, t, domain=ZZ)
C = [
    prod((Poly(h*t + n+1-h, t, domain=ZZ) for h in range(1, n+1)), start=one)
    for n in range(29)
]

def leading_minors(A):
    previous = one
    while A:
        pivot = A[0][0]
        yield pivot
        A = [
            [(pivot*A[i][j] - A[i][0]*A[0][j]).exquo(previous, auto=False)
             for j in range(1, len(A))]
            for i in range(1, len(A))
        ]
        previous = pivot

control = C[0]*C[2] - C[1]**2
assert control == Poly(t**2 + 3*t + 1, t, domain=ZZ)
print("control:", control.as_expr())

stats = {r: [0]*5 for r in range(5, 10)}
hits = []
smallest = None
for s in range(5):
    for e in (1, 2):
        A = [[C[s+i+e*j] for j in range(9)] for i in range(9)]
        for r, H in enumerate(leading_minors(A), 1):
            if r < 5:
                continue
            R = r*(r-1)//2
            T = r*s + (1+e)*R
            c = list(map(int, reversed(H.all_coeffs())))
            endpoint = e**R * prod(factorial(j)*factorial(s+e*j) for j in range(r))
            assert len(c) == T+1 and c == c[::-1] and c[0] == endpoint
            neg = [(p, v) for p, v in enumerate(c) if v < 0]
            if neg:
                p, v = neg[0]
                hits.append((r, s, e, p, T-p, v))
            record = (min(c), r, s, e, c.index(min(c)))
            smallest = record if smallest is None else min(smallest, record)
            row = stats[r]
            row[0] += 1
            row[1] += len(c)
            row[2] += len(neg)
            row[3] += c.count(0)
            row[4] += all(c[p] < c[p+1] for p in range(T//2))
            if (r, s, e) == (5, 0, 1):
                print("r=5,s=0,e=1 coefficients p=0,1,2,10:", *(c[p] for p in (0,1,2,10)))

print("r: [minors, coefficients, negative, zero, strictly increasing to midpoint]")
for r, row in stats.items():
    print(r, row)
print("minimum (value,r,s,e,p):", smallest)
print("negative hits (r,s,e,p,T-p,value):", sorted(hits))
```
