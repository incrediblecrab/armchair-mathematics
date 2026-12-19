```python
def divide(x, d):
    for i in range(d, len(x)):
        x[i] += x[i - d]

def multiply(x, d):
    for i in range(len(x) - 1, d - 1, -1):
        x[i] -= x[i - d]

def direct(m, T):
    x = [1] + [0] * T
    for j in range(1, m + 1):
        divide(x, j)
        multiply(x, 5*m + j)
    multiply(x, 1)
    multiply(x, 1)
    divide(x, 2*m - 1)
    divide(x, 3*m - 1)
    return x

N = 500
H = [1] + [0] * (100*N + 9)
total = zeros = negatives = 0
nonendpoint = nonincreasing_t = nondecreasing_n = 0
worst = previous = smallest = None

for m in range(2, 5*N + 1):
    divide(H, m)
    if m % 5 or m < 305:
        continue
    n = m // 5
    lo, hi = 15*m + 6, 20*m + 9
    shifts = (0, 5*m + 1, 10*m + 3, lo)
    layers = []
    for r, L in enumerate(shifts):
        x = H[:hi - L + 1]
        if r == 0:
            multiply(x, 1)
        else:
            for j in range(m-r+1, m+1):
                multiply(x, j)
            for j in range(2, r+1):
                divide(x, j)
        divide(x, 2*m - 1)
        divide(x, 3*m - 1)
        layers.append(x[lo-L:])
    check = direct(m, hi) if n in (61, 100) else None
    peak = last = None
    for t, A in enumerate(zip(*layers, strict=True), lo):
        odd, even = A[1] + A[3], A[0] + A[2]
        c = even - odd
        assert even > 0 and min(A) >= 0
        if check is not None:
            assert c == check[t]
        total += 1
        zeros += c == 0
        negatives += c < 0
        if c < 0:
            print("COUNTEREXAMPLE (n,t,A0,A1,A2,A3):", (n, t, *A), flush=True)
            raise SystemExit
        if smallest is None or c < smallest[0]:
            smallest = (c, n, t)
        if peak is None or odd*peak[1] > peak[0]*even:
            peak = (odd, even, n, t, A)
        if last is not None and odd*last[1] <= last[0]*even:
            nonincreasing_t += 1
        last = (odd, even)
    nonendpoint += peak[3] != hi
    if previous is not None and peak[0]*previous[1] >= previous[0]*peak[1]:
        nondecreasing_n += 1
    previous = peak
    if worst is None or peak[0]*worst[1] > worst[0]*peak[1]:
        worst = peak
    if n in (61, 62, 75, 100, 200, 300, 400, 500):
        print("n, peak_t, peak_ratio (display only):", n, peak[3],
              format(peak[0]/peak[1], ".9e"), flush=True)

print("n_range, degrees, zeros, negatives:", (61, N), total, zeros, negatives)
print("bands peaking off endpoint, nonincreasing t steps, nondecreasing n steps:",
      nonendpoint, nonincreasing_t, nondecreasing_n)
print("largest ratio (odd, even, n, t, A):", worst)
print("smallest (coefficient,n,t):", smallest)
```
