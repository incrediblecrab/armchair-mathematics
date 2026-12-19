```python
from math import comb
from sympy import factorint, isprime, primitive_root

def mul(a, b, p=0):
    v = [sum(a[i] * b[t-i] for i in range(t+1)) for t in range(len(a))]
    return [x % p for x in v] if p else v

def power(a, e, p=0):
    d = len(a) - 1
    v = [1] + [0] * d
    if a[0] == 0 and e > d:
        return [0] * (d+1)
    while e:
        if e & 1:
            v = mul(v, a, p)
        e >>= 1
        if e:
            a = mul(a, a, p)
    return v

def shift(a, t):
    return [0] * t + a[:len(a)-t]

def sub(a, b):
    return [x-y for x, y in zip(a, b)]

def profile(r):
    K = 2**(r-1)-1
    f = [(-1)**j * comb(r, j) for j in range(r+1)]
    delta = [0] * (r+4)
    for j, v in enumerate(f):
        delta[j] += v
        delta[j+2] -= K*v
        delta[j+3] += K*v
    return {r+2+j: v for j, v in enumerate(delta) if v}

def low_counts(profile, D):
    # Each arm contains an edge, so its weight is at least one.
    # Remove that one only after computing both kinds of conditional arm series.
    width = D+2
    table = {}
    for a in profile:
        fixed = [shift(power([int(i != b) for i in range(width)], a), b)
                 for b in range(width)]
        total = list(map(sum, zip(*fixed)))
        short = [sub(total, f) for f in fixed]
        spacer_fixed = [shift(v, t) for t, v in enumerate(short)]
        long_total = list(map(sum, zip(*spacer_fixed)))
        table[a] = [(short[h][1:], sub(long_total, spacer_fixed[h])[1:])
                    for h in range(D+1)]
    out = []
    for swap in (False, True):
        counts = [0] * (D+1)
        for h in range(D+1):
            v = [1] + [0] * (D-h)
            for a, signed in profile.items():
                arm = table[a][h][(signed > 0) ^ swap][:len(v)]
                v = mul(v, power(arm, abs(signed)))
                if not any(v):
                    break
            for i, x in enumerate(v, h):
                counts[i] += x
        out.append(counts)
    return out

def pole_values(profile, n, s):
    k = n-s
    assert 2*k > n and k > max(profile)+2
    p = k+1
    while not isprime(p):
        p += k
    z = pow(int(primitive_root(p)), (p-1)//k, p)
    assert pow(z, k, p) == 1
    assert all(pow(z, k//ell, p) != 1 for ell in factorint(k))
    iso = pow(1-z, -1, p)

    def star(t):
        return sum((-1)**j * comb(t-1, j) * pow(iso, t-1-j, p)
                   * pow(1-pow(z, j+1, p), -1, p) for j in range(t)) % p

    residues = []
    for swap in (False, True):
        v = [1] + [0]*s
        for a, signed in profile.items():
            # Coefficient t counts the complement when t vertices of this
            # arm are omitted from the connected component containing the hub,
            # weighted by the specialization of the omitted forest.
            arm = [comb(a, t)*pow(iso, t, p) % p for t in range(s+1)]
            if a+1 <= s:
                arm[a+1] += star(a+1)
            if ((signed > 0) ^ swap) and a+2 <= s:
                arm[a+2] += star(a+2)
            v = mul(v, power(arm, abs(signed), p), p)
        residues.append((-1)**(k-1)*v[s] % p)
    gap = (residues[0]-residues[1]) % p
    assert gap == (-1)**(k-1)*star(s) % p
    return p, z, *residues, gap

for r in range(4, 17, 2):
    ab = profile(r)
    m = sum(v for v in ab.values() if v > 0)
    assert sum(ab.values()) == 0
    n = 1 + 3*m + sum(a*abs(v) for a, v in ab.items())
    s = r+4
    moments = [sum(v*comb(a, j) for a, v in ab.items()) for j in range(r+2)]
    D = r+7
    A, B = low_counts(ab, D)
    first = next((i for i in range(D+1) if A[i] != B[i]), None)
    print("r,m,n,s,k =", (r,m,n,s,n-s), "binomial moment differences =", moments)
    print("coloring gaps at weights 2m+r+3 through 2m+r+7 =", sub(A,B)[r+3:])
    print("first differing weight in computed range =", None if first is None else 2*m+first)
    if r == 4:
        print("seed signed multiplicities by leaf count =", ab)
        if first is not None:
            print("seed coloring counts at first split =", (A[first], B[first]))
    print("pole certificate (prime, root, A-long, B-long, difference) =",
          pole_values(ab, n, s), flush=True)
```
