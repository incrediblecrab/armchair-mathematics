```python
from collections import defaultdict
from math import factorial, prod

# Propagate f(lambda) to each shape reachable by adding one corner.
# Thus each child accumulates the sum over its distinct corner removals.
level = {(): 1}
P = [[1]]
for s in range(1, 47):
    children = defaultdict(int)
    for shape, f in level.items():
        children[shape + (1,)] += f
        for i, width in enumerate(shape):
            if i == 0 or shape[i - 1] > width:
                children[shape[:i] + (width + 1,) + shape[i + 1:]] += f
    level = children
    row = [0] * (s + 1)
    for shape, f in level.items():
        row[shape[0]] += f * f
    assert sum(row) == factorial(s) and row[1] == row[s] == 1
    P.append(row)
del level, children

def convolution(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            c[i + j] += u * v
    return c

positive = zero = negative = 0
boundary_only = True
smallest_positive = None
witness = None
peak_trend = []
for r in range(18, 46):
    lhs = convolution(P[r - 1], P[r + 1])
    rhs = convolution(P[r], P[r])
    diff = [u - v for u, v in zip(lhs, rhs)]
    assert sum(diff) == factorial(r - 1) * factorial(r + 1) - factorial(r)**2
    zeros = []
    for d in range(2, 2 * r + 1):
        v = diff[d]
        if v < 0:
            negative += 1
            if witness is None:
                witness = (r, d, lhs[d], rhs[d])
        elif v == 0:
            zero += 1
            zeros.append(d)
        else:
            positive += 1
            if smallest_positive is None or v < smallest_positive[0]:
                smallest_positive = (v, r, d)
    boundary_only &= zeros == [2, 2 * r]
    peak = rhs.index(max(rhs))
    peak_trend.append((r, peak, 10**6 * diff[peak] // rhs[peak]))

print("Degrees 2..2r: positive, zero, negative =", positive, zero, negative)
print("Zero degrees exactly {2,2r} for every r:", boundary_only)
print("Smallest positive (value,r,d):", smallest_positive)
print("(r, first mode d of P_r^2, floor(10^6 * difference[d] / square[d])):",
      peak_trend)

if witness is not None:
    r, d, left, right = witness
    print("Counterexample (m,n,d), lhs, rhs, difference:",
          (r, r, d), left, right, left - right)

    # Independently certify the witness by enumerating partitions and hooks.
    def partitions(n, cap):
        if n == 0:
            yield ()
        else:
            for w in range(min(n, cap), 0, -1):
                for tail in partitions(n - w, w):
                    yield (w,) + tail

    def hook_row(s):
        row = [0] * (s + 1)
        fact = factorial(s)
        for shape in partitions(s, s):
            heights = [sum(w > j for w in shape) for j in range(shape[0])]
            hooks = prod(w - j + heights[j] - i - 1
                         for i, w in enumerate(shape) for j in range(w))
            f, rem = divmod(fact, hooks)
            assert rem == 0
            row[shape[0]] += f * f
        return row

    a, b, c = map(hook_row, (r - 1, r, r + 1))
    assert convolution(a, c)[d] == left < right == convolution(b, b)[d]
    print("Hook-length certificate totals:", left, right)
```
