```python
from collections import Counter, defaultdict
from math import comb, factorial, log2, prod

def histogram(y, k):
    paths = {y: 1}
    for r in range(k):
        nxt = defaultdict(int)
        for word, count in paths.items():
            for i in range(len(word) + 1):
                left, right = word[:i], word[i:]
                nxt[left + "0" + right] += count
                nxt[left + "1" + right] += count
        paths = nxt
    h = Counter()
    for count in paths.values():
        t, rem = divmod(count, factorial(k))
        assert rem == 0  # Each embedding has k! insertion orders.
        h[t] += 1
    N = len(y) + k
    assert sum(t * c for t, c in h.items()) == 2**k * comb(N, k)
    assert sum(h.values()) == sum(comb(N, j) for j in range(k + 1))
    return h

def reduced_ratio(hy, ha):
    # Signed prime exponents of Q(y)/Q(A).
    exps = Counter()
    for t in hy.keys() | ha.keys():
        weight = t * (hy[t] - ha[t])
        if not weight:
            continue
        v, p = t, 2
        while p * p <= v:
            while v % p == 0:
                exps[p] += weight
                v //= p
            p += 1
        if v > 1:
            exps[v] += weight
    exps = dict(sorted((p, e) for p, e in exps.items() if e))
    num = prod(p**e for p, e in exps.items() if e > 0)
    den = prod(p**(-e) for p, e in exps.items() if e < 0)
    return exps, num, den

for k, sizes in [(3, [2, 4, 8, 16, 32, 64]), (4, range(1, 17))]:
    first_win = None
    print("k m sign(Qy-Qa) exact_floor(log2(Qy/Qa)) H_y-H_A(bits,approx)")
    for m in sizes:
        a = "01" * m
        half = a[:m]
        y = half + half[::-1]
        hy, ha = histogram(y, k), histogram(a, k)
        exps, num, den = reduced_ratio(hy, ha)
        b = num.bit_length() - den.bit_length()
        if (num << max(-b, 0)) < (den << max(b, 0)):
            b -= 1
        sign = (num > den) - (num < den)
        Z = 2**k * comb(2*m + k, k)
        print(k, m, sign, b, format((log2(den) - log2(num)) / Z, ".10g"), flush=True)
        if num < den and first_win is None:
            first_win = m
            print("FIRST WIN:", "k =", k, "m =", m, "y =", y, "A =", a, "Z =", Z)
            print("h_y =", sorted(hy.items()), "h_A =", sorted(ha.items()))
            print("Qy/Qa signed prime exponents =", exps)
            print("reduced numerator/denominator bit lengths =", num.bit_length(), den.bit_length())
        if m == 2:
            print("m=2 reference: Qy/Qa signed prime exponents =", exps)
    print("First winning m for k =", k, ":", first_win, flush=True)
```
