```python
print("b rectangles even_ranks min_slope zero_slopes negative_slopes slope_one largest_k_with_slope_one(c,d,k)")
total_rectangles = total_ranks = 0
first_failure = None

for b in range(3, 8):
    limit = b * 1024 // 2
    # Reciprocal of prod(1-q^i, i=2..b), using exact integer division of series.
    reciprocal = [1] + [0] * limit
    for i in range(2, b + 1):
        for k in range(i, limit + 1):
            reciprocal[k] += reciprocal[k - i]

    rectangles = ranks = zeros = negatives = ones = 0
    minimum = deepest = None
    for c in range(b, 1025):
        if b * c % 2:
            continue
        d = b * c // 2
        slope = reciprocal[:d + 1]
        for shift in range(c + 1, c + b + 1):
            for k in range(d, shift - 1, -1):
                slope[k] -= slope[k - shift]

        rectangles += 1
        for k in range(2, d + 1, 2):
            s = slope[k]
            ranks += 1
            if minimum is None or s < minimum:
                minimum = s
            zeros += s == 0
            negatives += s < 0
            if s == 1:
                ones += 1
                if deepest is None or k > deepest[2]:
                    deepest = (c, d, k)
            if s <= 0 and first_failure is None:
                # Sum slopes to recover adjacent coefficients of G(b,c).
                prev = sum(slope[:k])
                curr = prev + s
                # On this half, [q^j]G(2,d) = floor(j/2)+1.
                first_failure = {
                    "(a,b,c,d;k)": (2, b, c, d, k),
                    "G(b,c)[k-1,k]": (prev, curr),
                    "D[k-1,k]": (prev - ((k - 1)//2 + 1), curr - (k//2 + 1)),
                    "slope_gap": s - 1,
                }

    print(b, rectangles, ranks, minimum, zeros, negatives, ones, deepest)
    total_rectangles += rectangles
    total_ranks += ranks

print("Total rectangles and positive even ranks:", total_rectangles, total_ranks)
print("First counterexample:", first_failure)
```
