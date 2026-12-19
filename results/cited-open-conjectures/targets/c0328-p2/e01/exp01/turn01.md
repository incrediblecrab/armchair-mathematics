```python
def gaussian_prefix(r, s, limit):
    # Work in Z[q]/(q^(limit+1)) using the defining product.
    p = [1] + [0] * limit
    for i in range(1, r + 1):
        for k in range(i, limit + 1):
            p[k] += p[k - i]
        for k in range(limit, s + i - 1, -1):
            p[k] -= p[k - (s + i)]
    return p

exceptions = [(5, 6), (5, 10), (5, 14), (6, 6), (6, 7),
              (6, 9), (6, 11), (6, 13), (7, 10)]
groups = [
    ("b=3", [(3, c) for c in range(4, 601, 2)]),
    ("b=4", [(4, c) for c in range(4, 601)]),
    ("Pak-Panova exceptions", exceptions),
]

for label, rectangles in groups:
    checks = even_plateaus = odd_plateaus = drops = 0
    min_even_gain = min_D_gain = None
    first_drop = None
    for b, c in rectangles:
        d = b * c // 2
        g = gaussian_prefix(b, c, d)
        h = gaussian_prefix(2, d, d)
        assert h == [1 + k // 2 for k in range(d + 1)]
        flat = []
        for k in range(1, d + 1):
            gain = g[k] - g[k - 1]
            D_gain = gain - (h[k] - h[k - 1])
            min_D_gain = D_gain if min_D_gain is None else min(min_D_gain, D_gain)
            if k % 2 == 0:
                checks += 1
                even_plateaus += (gain == 0)
                min_even_gain = gain if min_even_gain is None else min(min_even_gain, gain)
            elif k > 1:
                odd_plateaus += (gain == 0)
            if k > 1 and gain == 0:
                flat.append(k)
            if D_gain < 0:
                drops += 1
                if first_drop is None:
                    first_drop = dict(a=2, b=b, c=c, d=d, k=k,
                                      G=g[k-1:k+1], H=h[k-1:k+1],
                                      D=[g[j]-h[j] for j in (k-1, k)])
        if (b, c) in exceptions:
            print((b, c), "plateau endpoints after k=1:", flat)
        if (b, c) == (3, 8):
            print("3x8 at k=10,11:", "G", g[10:12], "H", h[10:12],
                  "D", [g[j]-h[j] for j in (10, 11)])
    print(label, dict(rectangles=len(rectangles), even_checks=checks,
                      even_plateaus=even_plateaus, odd_plateaus_after_1=odd_plateaus,
                      min_even_G_gain=min_even_gain, min_left_D_gain=min_D_gain,
                      drops=drops, first_drop=first_drop))
```
