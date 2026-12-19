```python
from fractions import Fraction
from collections import Counter

def scores(n, q):
    Q = q**(2*n)
    b = [(Q - q**(2*i)) // (q+1) for i in range(n+1)]
    c = [0] + [q**(i-1) * (q**i - (-1)**i) // (q+1) for i in range(1, n+1)]
    k = b[0]
    eigen = [((-1)**t * q**(2*n-t) - 1) // (q+1) for t in range(n+1)]
    theta = eigen[2]
    assert k == eigen[0] and theta == max(eigen[1:])

    u = [Fraction(1), Fraction(theta, k)]
    for i in range(1, n):
        a = k - b[i] - c[i]
        u.append(((theta-a)*u[i] - c[i]*u[i-1]) / b[i])
    assert theta*u[n] == c[n]*u[n-1] + (k-c[n])*u[n]
    assert all(u[i-1] > u[i] for i in range(1, n+1))
    return {i: i*i*(1-u[1])/(1-u[i]) for i in range(1, n+1)}

two_step, one_step, winners = Counter(), Counter(), Counter()
smallest_gap = candidate = None
graphs = 0

for n in range(5, 33):
    for q in (2, 3, 4, 5, 7, 8, 9):
        T = scores(n, q)
        graphs += 1
        first = n//2 + 1
        for i in range(first, n-1):
            gap = T[i+2] - T[i]
            two_step[(gap > 0) - (gap < 0)] += 1
            if smallest_gap is None or gap < smallest_gap[0]:
                smallest_gap = (gap, n, q, i)
            if candidate is None and T[i] > max(T[n-1], T[n]):
                candidate = (n, q, i, T[i], T[n-1], T[n])
        for i in range(1, n):
            gap = T[i+1] - T[i]
            one_step[(gap > 0) - (gap < 0)] += 1
        best = max(T[i] for i in range(first, n+1))
        winners[tuple(n-i for i in range(first, n+1) if T[i] == best)] += 1
        if (n, q) == (5, 2):
            print("n=5, q=2 eligible scores:", {i: str(T[i]) for i in range(first, n+1)})

print("Parameter pairs:", graphs)
print("Eligible two-step comparisons (increase, tie, reversal):", [two_step[s] for s in (1, 0, -1)])
print("All one-step comparisons (increase, tie, reversal):", [one_step[s] for s in (1, 0, -1)])
gap, n, q, i = smallest_gap
print(f"Smallest eligible T[i+2]-T[i]: {gap} at n={n}, q={q}, i={i}")
print("Maximizer offsets from diameter, with counts:", dict(winners))
print("First strict counterexample (n,q,i,T_i,T_(n-1),T_n):", candidate)
```
