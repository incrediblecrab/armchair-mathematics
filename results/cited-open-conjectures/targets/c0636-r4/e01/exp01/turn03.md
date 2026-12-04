```python
from fractions import Fraction

def divide(x, d):
    for i in range(d, len(x)):
        x[i] += x[i-d]

def multiply(x, d):
    for i in range(len(x)-1, d-1, -1):
        x[i] -= x[i-d]

# Complete the same band below n=61, retaining only folded degrees t <= D/2.
H = [1] + [0]*6009
counts = dict(degrees=0, zeros=0, negatives=0, nonincreasing_t_steps=0)
empty, off_endpoint, nondecreasing_peaks = [], [], []
worst = previous = smallest = None
for m in range(2, 301):
    divide(H, m)
    if m % 5:
        continue
    n = m//5
    lo = 15*m+6
    hi = min(20*m+9, (5*m*m-5*m+4)//2)
    if hi < lo:
        empty.append(n)
        continue
    layers = []
    for r in range(4):
        L = 5*m*r + r*(r+1)//2
        x = H[:hi-L+1]
        if r:
            for j in range(m-r+1, m+1):
                multiply(x, j)
            for j in range(2, r+1):
                divide(x, j)
        else:
            multiply(x, 1)
        divide(x, 2*m-1)
        divide(x, 3*m-1)
        layers.append(x[lo-L:])
    assert layers[3][0] == 1

    # Independent comparison using the defining Gaussian product.
    direct = [1]+[0]*hi
    for j in range(1, m+1):
        divide(direct, j)
        multiply(direct, 5*m+j)
    multiply(direct, 1)
    multiply(direct, 1)
    divide(direct, 2*m-1)
    divide(direct, 3*m-1)
    peak = last = None
    for t, A in enumerate(zip(*layers, strict=True), lo):
        odd, even = A[1]+A[3], A[0]+A[2]
        c = even-odd
        assert c == direct[t] and even > 0
        counts["degrees"] += 1
        counts["zeros"] += c == 0
        counts["negatives"] += c < 0
        if c < 0:
            print("COUNTEREXAMPLE:", (n, t, *A))
            raise SystemExit
        R = Fraction(odd, even)
        if last is not None and R <= last:
            counts["nonincreasing_t_steps"] += 1
        if peak is None or R > peak[0]:
            peak = (R, n, t, A)
        if smallest is None or c < smallest[0]:
            smallest = (c, n, t)
        last = R
    if peak[2] != hi:
        off_endpoint.append((n, peak[2], hi))
    if previous is not None and peak[0] >= previous[0]:
        nondecreasing_peaks.append(n)
    if worst is None or peak[0] > worst[0]:
        worst = peak
    previous = peak

print("counts:", counts, "empty folded bands:", empty)
print("off-endpoint peaks (n,t,endpoint):", off_endpoint)
print("nondecreasing peak steps ending at n:", nondecreasing_peaks)
print("worst (ratio,n,t,A), smallest (coefficient,n,t):", worst, smallest)
print("n=60 peak:", previous)
```
