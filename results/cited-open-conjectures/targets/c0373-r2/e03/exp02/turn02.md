```python
from math import comb, factorial, prod

def shoulder(n, k):
    d = n-k
    assert 0 <= d and k >= 1 and n < 2*k+2
    term = comb(n, d)**2 * factorial(d)
    total = term
    for h in range(d):
        num = term * (2*k+2*h) * (2*k+2*h+1) * (d-h)
        den = (h+1) * (2*k+h) * (k+h+1)**2
        term, rem = divmod(num, den)
        assert rem == 0
        total += -term if h % 2 == 0 else term
    return total

def partitions(d, cap):
    if d == 0:
        yield ()
    for i in range(min(d, cap), 0, -1):
        for rest in partitions(d-i, i):
            yield (i,) + rest

def hook_count(n, k):
    ans = 0
    for tail in partitions(n-k, k):
        shape = (k,) + tail
        hooks = prod(row-j + sum(s > j for s in shape[i+1:])
                     for i, row in enumerate(shape) for j in range(row))
        f, rem = divmod(factorial(n), hooks)
        assert rem == 0
        ans += f*f
    return ans

Q, D = 1 << 384, 10**12

def enclose(num, den):
    return num*Q // den, -(-num*Q // den)

def advance(left, center, right):
    a, b = center
    lo = a*a * (Q-left[1]) * (Q-right[1])
    hi = b*b * (Q-left[0]) * (Q-right[0])
    return lo // (Q*(Q-a)**2), -(-hi // (Q*(Q-b)**2))

print("p n k | floors at scale 10^12: m*(1-q0), q[p-1], q[p] | first central q<3/8", flush=True)
for p in range(1, 12):
    m = 1 << p
    n, k = m*m, m*m-m
    sites = range(k-p-1, k+p+2)
    row = [0, 1, 13, 9, 1] if p == 1 else [shoulder(n, i) for i in sites]
    if p in (2, 3):
        assert row == [hook_count(n, i) for i in sites]
    i = len(row)//2
    scaled_gap = D*m*(row[i]**2-row[i-1]*row[i+1]) // row[i]**2
    q = [enclose(a*c, b*b) for a,b,c in zip(row, row[1:], row[2:])]
    direct = row if p <= 7 else None
    floors, crossing = [], None
    for j in range(p+1):
        assert all(0 <= a <= b < Q for a,b in q), (p, j, "uncertified sign")
        lo, hi = q[len(q)//2]
        if direct is not None:
            i = len(direct)//2
            num, den = direct[i-1]*direct[i+1], direct[i]**2
            assert lo*den <= Q*num <= hi*den
            below = 8*num < 3*den
            value = D*num // den  # Exact even if q lies on a decimal boundary.
        else:
            assert 8*hi < 3*Q or 8*lo >= 3*Q
            below = 8*hi < 3*Q
            if j >= p-1:
                assert D*lo//Q == D*hi//Q
                value = D*lo//Q
        if below and crossing is None:
            crossing = j
        if j >= p-1:
            floors.append(value)
        if j < p:
            q = [advance(a,b,c) for a,b,c in zip(q, q[1:], q[2:])]
            if direct is not None:
                direct = [b*b-a*c for a,b,c in zip(direct, direct[1:], direct[2:])]
                assert min(direct) > 0
    print(p, n, k, "|", scaled_gap, *floors, "|", crossing, flush=True)
```
