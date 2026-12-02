```python
def gaussian(r, w):
    # Extract the product in Z[q]/(q^(rw+1)); rw is the full degree.
    n = r * w
    p = [1] + [0] * n
    for i in range(1, r + 1):
        for j in range(i, n + 1):
            p[j] += p[j - i]
        for j in range(n, w + i - 1, -1):
            p[j] -= p[j - w - i]
    return p

ranks = zeros = 0
midpoint_pairs = {0: set(), 1: set()}
for t in range(2, 513):
    A, B = gaussian(3, 2*t), gaussian(2, 3*t)
    D = [a - b for a, b in zip(A, B)]
    assert D[0] == 0 and D == D[::-1], t
    m = 3*t
    for j in range(1, m + 1):
        h3, h2 = A[j] - A[j-1], B[j] - B[j-1]
        gap = h3 - h2
        R = j // 6 + int(j % 6 != 1)
        predicted = R - int(j % 2 == 0) if j <= 2*t else (m-j)//3
        if gap < 0 or gap != predicted or (j >= m-2 and gap != 0):
            raise ValueError(dict(parameters=(2, 3, 2*t, 3*t), j=j,
                                  A=A[j-1:j+1], B=B[j-1:j+1],
                                  gap=gap, predicted=predicted))
        ranks += 1
        zeros += (gap == 0)
    midpoint_pairs[t % 2].add((h3, h2))
    if t == 2:
        print("t=2, ranks 5 and 6:", "G(3,4) =", A[5:7],
              "G(2,6) =", B[5:7])
print("t=2..512; ranks checked:", ranks, "zero gaps:", zeros,
      "negative gaps: 0; formula mismatches: 0")
print("Midpoint slope pairs by t parity:", midpoint_pairs)
```
