```python
from math import comb, factorial, gcd
from fractions import Fraction
from functools import reduce

R, K = 48, 6
Z = 2*K + 1
P = 2*R - 2
T = (P + Z - 1)//2

def mul(a, b):
    c = [0]*Z
    for i, x in enumerate(a):
        if x:
            for j in range(Z-i):
                if b[j]:
                    c[i+j] += x*b[j]
    return c

def sub(a, b):
    return [x-y for x, y in zip(a, b)]

def quo(a, b):
    assert b[0]
    rem = a[:]
    q = [0]*Z
    for i in range(Z):
        if not rem[i]:
            continue
        x = Fraction(rem[i], b[0])
        if x.denominator == 1:
            x = x.numerator
        q[i] = x
        for j in range(1, Z-i):
            if b[j]:
                rem[i+j] -= x*b[j]
    return q

def moments(w):
    rows = []
    for n in range(1, P+2):
        f = [1] + [0]*T
        for h in range(1, (n-1)//2+1):
            # Paired factors h,n-h in (8.1), with a+b=1, ab=w.
            v = h*(n-h) + (n-2*h)**2*w
            for j in range(T, 1, -1):
                f[j] += n*f[j-1] + v*f[j-2]
            f[1] += n
        if n % 2 == 0:
            for j in range(T, 0, -1):
                f[j] += (n//2)*f[j-1]
        rows.append(f)
    mu = []
    for p in range(P+1):
        f = rows[0]
        assert not any(f[:(p+1)//2])
        mu.append([0 if (p+e)%2 else f[(p+e)//2] for e in range(Z)])
        rows = [sub(y, x) for x, y in zip(rows, rows[1:])]
    return mu

def leading_dets(w):
    # cur[j-i] = <p_i, X^j> for the monic orthogonal polynomials
    # of the formal moment functional <X^p> = mu[p].
    cur = moments(w)
    prev = None
    old_sum = [0]*Z
    det = [1] + [0]*(Z-1)
    out = {}
    for i in range(R):
        h = cur[0]
        assert h[0] == factorial(i)
        det = mul(det, h)
        assert not any(det[1::2])
        assert all(Fraction(v).denominator == 1 for v in det)
        if i >= 2:
            out[i+1] = tuple(map(int, det[::2]))
        if i+1 == R:
            break
        new_sum = quo(cur[1], h)
        alpha = sub(new_sum, old_sum)
        beta = quo(h, prev[0]) if i else None
        nxt = []
        for j in range(1, len(cur)-1):
            val = sub(cur[j+1], mul(alpha, cur[j]))
            if i:
                val = sub(val, mul(beta, prev[j+1]))
            nxt.append(val)
        old_sum, prev, cur = new_sum, cur, nxt
    return out

# Degree certificate for interpolation: in [t^q]log Q_n each power
# w^l has l <= floor(q/2) and index degree <= q+1 <= 2q-l
# (also for q=1). Exponentiation preserves the bound 2h-l at t^h.
# Thus Delta^p kills terms with l > 2h-p, so [z^e]M and [z^e]det M
# have w-degree <= e. Node 13 is an additional exact check.
samples = [leading_dets(w) for w in range(2*K+2)]

def interpolate(vals, degree):
    coeff = [0]*(degree+1)
    falling = [1]
    diff = vals[:]
    for j in range(degree+1):
        q, rem = divmod(diff[0], factorial(j))
        assert rem == 0
        for l, v in enumerate(falling):
            coeff[l] += q*v
        falling = [x-j*y for x, y in zip([0]+falling, falling+[0])]
        diff = [y-x for x, y in zip(diff, diff[1:])]
    assert not any(diff)
    assert all(sum(c*w**l for l, c in enumerate(coeff)) == v
               for w, v in enumerate(vals))
    return coeff

def half_pascal(n):
    row = [1]
    for j in range(1, n//2+1):
        row.append(row[-1]*(n-j+1)//j)
    return row

half = {k: [0, 0, 0] for k in range(2, K+1)}
full = {k: [0, 0, 0] for k in half}
worst = {k: (0, 1, None) for k in half}
smallest = {k: None for k in half}
signed_layers = {k: 0 for k in half}
zero_layers, first_negative = [], None
L = 1
for r in range(1, R+1):
    L *= factorial(r-1)
    if r < 3:
        continue
    d, B = comb(r, 2), comb(r, 3)
    assert all(tab[r][0] == L for tab in samples)
    c1 = interpolate([tab[r][1] for tab in samples], 2)
    assert c1 == [L*(B+d), L*(2*B+d), -(L*B)//2]
    for k in range(2, K+1):
        m = d+k
        if m > r*r:
            continue
        c = interpolate([tab[r][k] for tab in samples], 2*k)
        assert not any(c[m//2+1:])
        if not any(c):
            zero_layers.append((r, k))
        signed_layers[k] += int(any(v < 0 for v in c))
        g = reduce(gcd, c, 0) or 1
        terms = [(l, v//g, half_pascal(m-2*l)) for l, v in enumerate(c) if v]
        audit = []
        for u in range(m//2+1):
            pos = neg = 0
            for l, v, row in terms:
                if l <= u:
                    term = v*row[u-l]
                    if term >= 0:
                        pos += term
                    else:
                        neg -= term
            val = pos-neg
            sign = 0 if val > 0 else 1 if val == 0 else 2
            half[k][sign] += 1
            full[k][sign] += 1 if 2*u == m else 2
            if val > 0:
                entry = (val*g, r, u)
                if smallest[k] is None or entry < smallest[k]:
                    smallest[k] = entry
            if val < 0 and first_negative is None:
                first_negative = (r, k, u, r*r-m, m-u, val*g)
            wn, wd, _ = worst[k]
            if pos and neg*wd > wn*pos:
                q = gcd(neg, pos)
                worst[k] = (neg//q, pos//q, (r, u))
            if r == 3:
                audit.append(val*g)
        if r == 3:
            print("r=3 k=", k, "coefficients u=0..floor(m/2):", audit)

print("k=1 formula verified at ranks 3..48")
print("identically zero layers (r,k):", zero_layers)
for k in half:
    n, den, where = worst[k]
    print("k", k, "half/full counts (+,0,-)", half[k], full[k],
          "layers with a negative w-coefficient", signed_layers[k],
          "minimum positive (value,r,u)", smallest[k],
          "maximum negative/positive contribution", Fraction(n, den), "at (r,u)", where)
print("first negative (r,k,u,x-degree,b-degree,coefficient):", first_negative)
```
