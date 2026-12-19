```python
def gaussian_prefix(r, s, d):
    # Expand the paper's product modulo q^(d+1), using integer coefficients.
    p = [1] + [0] * d
    for i in range(1, r + 1):
        for k in range(i, d + 1):
            p[k] += p[k - i]          # divide by 1 - q^i
        for k in range(d, s + i - 1, -1):
            p[k] -= p[k - s - i]      # multiply by 1 - q^(s+i)
    return p

rectangles = [(5, 6), (5, 10), (5, 14), (6, 6), (6, 7),
              (6, 9), (6, 11), (6, 13), (7, 10)]
tested = drops = 0
for b, c in rectangles:
    d = b * c // 2
    assert 2 * d == b * c
    p = gaussian_prefix(b, c, d)
    t = gaussian_prefix(2, d, d)
    assert t == [1 + k // 2 for k in range(d + 1)]
    h = [p[k] - p[k - 1] for k in range(1, d + 1)]
    even_h = h[1::2]  # ordered by k = 2, 4, ..., 2*floor(d/2)
    tested += len(even_h)
    print(f"{(b,c)=} {d=} even_H={even_h} "
          f"plateaus_k>=2={[k for k in range(2, d+1) if h[k-1] == 0]}")
    f = [x - y for x, y in zip(p, t)]
    for k in range(1, d + 1):
        if f[k] < f[k - 1]:
            drops += 1
            print("WITNESS (a,b,c,d):", (2, b, c, d),
                  "difference coefficients (degree,value):",
                  [(k-1, f[k-1]), (k, f[k]),
                   (2*d-k, f[k]), (2*d-k+1, f[k-1])])
print("Even degrees tested:", tested, "| left-half drops at any degree:", drops)
```
