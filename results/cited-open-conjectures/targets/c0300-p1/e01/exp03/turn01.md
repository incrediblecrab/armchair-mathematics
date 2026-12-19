```python
from fractions import Fraction

# Vertices 0,...,5 are p in boundary order; 6=u, 7=v.
edges = [(6, 7), (6, 0), (0, 1), (1, 2), (2, 7),
         (6, 5), (5, 4), (4, 3), (3, 7)]
sets = [m for m in range(256)
        if all(not ((m >> a) & (m >> b) & 1) for a, b in edges)]
states = range(8)

def project(m, ports):
    return sum(((m >> v) & 1) << j for j, v in enumerate(ports))

def tile(s, d=0, root=None):
    left = [(s+j) % 6 for j in (0, 1, 2)]
    right = [(s+j) % 6 for j in (5, 4, 3)]
    M = [[None]*8 for _ in states]
    for m in sets:
        if root is not None and not (m & (1 << root)):
            continue
        L, Y = project(m, left), project(m, right)
        for X in states:
            if X & L & (6 if d else 7):
                continue
            gain = m.bit_count()
            if d:
                # The two endpoint choices forbid the first/last path vertices.
                blocked = (X & 1) | ((L & 1) << (d-1))
                gain += max(z.bit_count() for z in range(1 << d)
                            if not (z & blocked or z & (z << 1)))
            if M[X][Y] is None or gain > M[X][Y]:
                M[X][Y] = gain
    return M

def mul(A, B):
    return [[max((A[i][k] + B[k][j] for k in states
                  if A[i][k] is not None and B[k][j] is not None),
                 default=None) for j in states] for i in states]

def diagmax(A):
    return max(A[i][i] for i in states if A[i][i] is not None)

P = mul(tile(0), tile(1))
E = {d: [mul(tile(0, root=r), tile(1, d)) for r in (None, 6, 7)]
     for d in (1, 4)}

# An entrywise translation P^b = P^a + h propagates to all later powers.
powers = [[[0 if i == j else None for j in states] for i in states]]
seen, period = {}, None
for k in range(1, 129):
    Q = mul(powers[-1], P)
    powers.append(Q)
    peak = max(x for row in Q for x in row if x is not None)
    key = tuple(None if x is None else x-peak for row in Q for x in row)
    if period is None and key in seen:
        a, old_peak = seen[key]
        period = (a, k, peak-old_peak)
    seen[key] = (k, peak)
    if period is not None and k >= 8:
        break

traces = [diagmax(powers[j]) for j in range(1, 9)]
print("max diagonals of P^1,...,P^8:", traces)
print("bulk per tile:", max(Fraction(x, 2*j) for j, x in enumerate(traces, 1)))
print("translation (a,b,h) for P^b = P^a + h:", period)
print("t | d=1 (alpha,Bu,Bv) | d=4 (alpha,Bu,Bv)")
end = period[1] if period else len(powers)-1
for k in range(1, max(4, end)+1):
    print(2*k+2, *(tuple(diagmax(mul(F, powers[k])) for F in E[d])
                    for d in (1, 4)), sep=" | ")
```
