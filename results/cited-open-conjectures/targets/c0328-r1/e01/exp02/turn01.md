```python
def slopes(h, w, limit):
    # Coefficients of (1-q)[h+w choose h]_q from the defining product.
    f = [1] + [0] * limit
    for i in range(2, h + 1):
        for k in range(i, limit + 1):
            f[k] += f[k - i]
    for i in range(w + 1, w + h + 1):
        for k in range(limit, i - 1, -1):
            f[k] -= f[k - i]
    return f

def P(n):
    return (n*n + 6*n + 12) // 12 if n >= 0 else 0

def H(n):
    return n // 2 + 1 if n >= 0 else 0

tested = negatives = 0
first_negative = None
for m in range(2, 513):
    mid = 6*m
    s4 = slopes(4, 3*m, mid)
    s3 = slopes(3, 4*m, mid)
    D = [x - y for x, y in zip(s4, s3)]
    for k, value in enumerate(D):
        r = mid - k
        e = r % 2
        assert s4[k] == P((k - 3*e)//2) - P(k - 3*m - 1), (m, k, "width 4")
        if r <= 2*m:
            assert s3[k] == r//3 + (e == 0), (m, k, "width 3")
        # Removing solutions with no part 4 gives a formula on the whole half.
        A = (k - 4 - 3*e)//2
        B = k - 3*m - 1
        assert value == P(A) - P(B) + H(k - 4*m - 1), (m, k, "difference")
        assert A >= B or r in (0, 1, 3), (m, r)
        tested += 1
        if value < 0:
            negatives += 1
            if first_negative is None:
                first_negative = (m, k, s4[k], s3[k], value)
    assert (D[mid], D[mid-1], D[mid-3]) == (m//2, 0, (m-1)//2), m
    if m == 2:
        from itertools import accumulate
        print("m=2 coefficients, degrees 0 through 12:", list(accumulate(D)))
    if m in (2, 3, 4, 5, 511, 512):
        print("m, (width 4, width 3) at midpoint-1 and midpoint:",
              m, (s4[-2], s3[-2]), (s4[-1], s3[-1]))
print("first-half slopes tested:", tested, "negative:", negatives, "first:", first_negative)
```
