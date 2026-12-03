```python
from math import isqrt
from sympy import expand, symbols

def H(k):
    s = 3*k - 1 - (k % 2)
    return (s*s - 1) // 24

def square(x):
    return isqrt(x)**2 == x

K = 1000
benchmark = shifted = 0
ties = []
deficits = set()
for N in range(1, H(K + 1) + 1):
    benchmark += square(1 + 24*(N - 1))
    shifted += square(25 + 24*(N - 1))
    if N >= 6:
        deficits.add(benchmark - shifted)
        if benchmark == shifted:
            ties.append((N, benchmark))

assert ties == [(H(k + 1), k) for k in range(4, K + 1)]
print("Lengths checked: 6 through", N, "; deficits:", sorted(deficits))
print("Ties:", len(ties), "; first and last (N,count):", ties[0], ties[-1])

N = H(13)
for a in (1, 25):
    hits = [n for n in range(N) if square(a + 24*n)]
    print(f"N={N}, q=24, a={a}: count={len(hits)}, indices={hits}")

print("Admissible root residues mod 24:", [r for r in range(24) if r*r % 24 == 1])
t, j = symbols("t j", integer=True, nonnegative=True)
def span(first, last):
    return expand((last**2 - first**2) / 24)

# Last roots for k consecutive admissible roots starting at 1 and 5.
for parity, last1, last5 in [
    ("k=2t, t>=1", 6*t - 1, 6*t + 1),
    ("k=2t+1, t>=0", 6*t + 1, 6*t + 5),
]:
    best = span(1, last1)
    for first, last in [(1, last1), (5, last5)]:
        excess = span(first + 6*j, last + 6*j) - best
        print(f"{parity}, start={first}+6j: span minus H(k) =", expand(excess).collect(j))
```
