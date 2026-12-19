```python
from math import comb, factorial, gcd
from collections import Counter
from fractions import Fraction

def coefficients(s, n, sign):
    product = 1
    row = []
    for j in range(n + 1):
        row.append(comb(2*n-j, n) * product * (factorial(n)//factorial(j)) * s**(n-j))
        product *= s*(n-j) + sign
    return row

def small_powers(e):
    v, result = 1, set()
    while v**e <= 4108:
        result.add(v**e)
        v += 1
    return result

def is_convergent(p, q, k, s):
    # The two finite CF expansions of p/q give its two cylinder endpoints.
    x, y = p, q
    a, b, c, e = 0, 1, 1, 0
    while y:
        h, rem = divmod(x, y)
        x, y = y, rem
        a, b, c, e = b, a+h*b, e, c+h*e
    assert (b, e) == (p, q)
    left = (p+a)**s - k*(q+c)**s
    right = (2*p-a)**s - k*(2*q-c)**s
    return (left < 0) != (right < 0)

best, orders, counts = {}, Counter(), Counter()

def record(label, x, y, data):
    if label not in best or x*best[label][1] > y*best[label][0]:
        g = gcd(x, y)
        best[label] = x//g, y//g, data

for s in (4, 5, 7, 11, 13):
    powers, previous_shape = small_powers(s), small_powers(s-1)
    for n in range(1, 33):
        A, B = (coefficients(s, n, sign) for sign in (1, -1))
        content = gcd(*A, *B)
        A, B = [a//content for a in A], [b//content for b in B]
        rows = {u: [(a*u**j, b*u**j) for j, (a, b) in enumerate(zip(A, B))]
                for u in range(-12, 13) if u}
        for t in range(2, 4097):
            if B[-1] % t:
                continue
            for u, row in rows.items():
                if 2*abs(u) > t or gcd(t, u) != 1:
                    continue
                counts["specializations"] += 1
                # t and t+u are coprime, and gcd(s,s-1)=1.
                if t in powers and t+u in powers:
                    continue
                k = t**(s-1)*(t+u)
                r = v = 0
                for a, b in row:
                    r, v = r*t+a, v*t+b
                g = gcd(t*r, v)
                p, q = t*r//g, v//g
                if p*q <= 1 or gcd(p, k) != 1:
                    continue
                counts["eligible_before_CF"] += 1
                H, T = p**s, k*q**s
                d, M = H-T, min(H, T)
                P = abs(d)*p*k*q
                X, Y = M*M, P**3
                counts["smaller_wins_before_CF"] += X > Y
                counts["larger_wins_before_CF"] += max(H, T)**2 > Y
                data = (s, n, t, u, k, p, q, d, g, M, P)
                record("all_before_CF", X, Y, data)
                if not is_convergent(p, q, k, s):
                    continue
                orders[n] += 1
                if ((s <= 10 and k <= 5000 and q <= 10**7)
                    or (s == 4 and q <= 100000) or (s == 5 and q <= 3000)):
                    continue
                counts["outside_boxes"] += 1
                record("outside_boxes", X, Y, data)
                # k is an (s-1)st power iff t+u is; the research log also
                # reports a structured search on that shape with unspecified bases.
                if t+u not in previous_shape:
                    counts["outside_boxes_and_power_shape"] += 1
                    record("outside_boxes_and_power_shape", X, Y, data)
                    if n >= 2:
                        record("outside_boxes_and_power_shape_n>=2", X, Y, data)

print(dict(counts))
print("convergents by Pade order:", sorted(orders.items()))
for label, (x, y, data) in best.items():
    print(label, "score =", Fraction(x, y), "(s,n,t,u,k,p,q,d,g,M,P) =", data)
```
