```python
from functools import cache

@cache
def G(r, s):
    if r == 0 or s == 0:
        return (1,)
    coeff = [0] * (r*s + 1)
    for k, v in enumerate(G(r-1, s)):
        coeff[k] += v
    for k, v in enumerate(G(r, s-1), start=r):
        coeff[k] += v
    return tuple(coeff)

pairs = [(5,6), (5,10), (5,14), (6,6), (6,7), (6,9), (6,11), (6,13), (7,10)]
total = 0
for b, c in pairs:
    d = b*c // 2
    wide, narrow = G(b, c), G(2, d)
    even = range(2, d+1, 2)
    total += len(even)
    plateaus = [k for k in range(2, d+1) if wide[k] == wide[k-1]]
    print((b, c), "d =", d,
          "even plateaus =", [k for k in plateaus if k % 2 == 0],
          "odd plateaus (k >= 3) =", [k for k in plateaus if k % 2],
          "min even gain =", min(wide[k] - wide[k-1] for k in even))
    for k in range(1, d+1):
        narrow_gain = narrow[k] - narrow[k-1]
        assert narrow_gain == int(k % 2 == 0)
        H = wide[k] - wide[k-1] - narrow_gain
        if H < 0:
            print("COUNTEREXAMPLE:", (2, b, c, d), "k =", k,
                  "wide adjacent =", wide[k-1:k+1],
                  "narrow adjacent =", narrow[k-1:k+1], "H =", H)
print("Total even ranks checked:", total)
```
