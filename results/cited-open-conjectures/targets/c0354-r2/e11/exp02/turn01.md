```python
from math import comb

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def H(n, h):
    # By symmetry, sum levels 0 through n-h.
    term = total = 1
    for i in range(1, n - h + 1):
        term = term * (n - i + 1) // i
        total += term
    return total

def dimension(r):
    den = 4 * 3**r
    return 4 * ((4**r + den - 1) // den)

def all_split_max(a, t):
    n = 2*a
    counts = {}
    tail = increment = 1
    for s in range((n - 2*t)//2 + 1):
        j = t + 2*s
        counts[j] = tail
        if j + 1 <= n - t:
            counts[j + 1] = 2*tail
        num = increment * (t + 2*s) * (t + 2*s - 1)
        den = (s + 1) * (t + s)
        assert num % den == 0
        increment = num // den
        tail = 4*tail + increment
    scores = {j: v * counts[n-j] for j, v in counts.items()}
    best = max(scores.values())
    return best, [j for j, v in scores.items() if v == best]

def profile_check(r, a, t, m, h, expected):
    # Exact orbits by shared trace and private counts inside/outside [r].
    k = h - 1
    low = [(i, k-i) for i in range(r+1) if 0 <= k-i <= m-r]
    adds = [(i,j) for i,j in low if i == 0]
    dels = {(i,j) for i,j in low if any(
        i+x >= r and j+y >= m-r for x,y in adds)}
    assert dels == {(i,j) for i,j in low if adds and i == r}
    rows, counts = [], [0]*4
    for z in range(4):  # binary 10 uses the first shared bit
        for i in range(r+1):
            for j in range(m-r+1):
                if i+j >= h or (i+j == k and (
                    z == 3 or (z == 2 and (i,j) not in dels)
                    or (z == 1 and (i,j) in adds))):
                    rows.append((z,i,j))
                    counts[z] += C(r,i)*C(m-r,j)
    pmin = min((z&w).bit_count() + max(0,i+x-r) + max(0,j+y-(m-r))
               for z,i,j in rows for w,x,y in rows)
    # The zero factor is identical on inverted, exchanged shared bits.
    def swap(z):
        return ((z & 1) << 1) | (z >> 1)
    actual = sum(counts[z]*counts[swap(3^z)] for z in range(4))
    assert pmin >= t and actual == expected
    print("orbit certificate: r, slice counts 00/01/10/11, minimum factor intersection, size:",
          r, counts, pmin, actual)

print("Scaled columns are floors in millionths: a*(M-F)/M, (d/K)/(3/4)^r, (u/K)/(1/4)^r.")
for r in range(1, 43):
    a = dimension(r)
    t, m, h = a//2, a-1, 3*a//4
    k = h-1
    if r > m:
        print("undefined private slice: r,a,m =", r,a,m)
        continue
    K = C(m,k)
    H0 = H(m,h)
    H1 = H0 + K
    M = (H0+H1)**2
    u, raw_d = C(m-r,k), C(m-r,k-r)
    d = raw_d if u else 0  # delete exactly the actual covering neighborhood
    gain = 2*H0*u + u*u - 2*H1*d + d*d
    assert u <= d <= K and gain <= 2*d*(d-K) <= 0
    if a <= 3200:
        best, splits = all_split_max(a,t)
        assert best == M and splits == [a]
    if not u:
        print("empty additions: r,a,actual d,literal binomial d =", r,a,d,raw_d)
    if r in (1,14,15):
        profile_check(r,a,t,m,h,M+gain)
        print("exact r,a,t,H0,H1,K,u,d,M,gain =", r,a,t,H0,H1,K,u,d,M,gain)
    if r in (1,14,15,16,20,24,28,32,36,40,42):
        print("trend", r,a,(-gain)*a*10**6//M,
              d*4**r*10**6//(K*3**r), u*4**r*10**6//K)

# Independently enumerate every choice of additions at two small core sizes.
for a in (4,8):
    m, t, h = a-1, a//2, 3*a//4
    layer = [v for v in range(1<<m) if v.bit_count() == h-1]
    K, full = len(layer), (1<<m)-1
    neighbors = [sum(1<<i for i,w in enumerate(layer) if v|w == full)
                 for v in layer]
    degrees = {b.bit_count() for b in neighbors}
    assert degrees == {C(h-1,t-1)}
    H0, H1 = H(m,h), H(m,h-1)
    stats = [0,0,None]  # choices, ties, best nonempty proper gain
    def visit(i,u,covered):
        if i < K:
            visit(i+1,u,covered)
            visit(i+1,u+1,covered | neighbors[i])
        else:
            d = covered.bit_count()
            gain = 2*H0*u + u*u - 2*H1*d + d*d
            assert d >= u and gain <= 0
            stats[0] += 1
            stats[1] += gain == 0
            if 0 < u < K and (stats[2] is None or gain > stats[2]):
                stats[2] = gain
    visit(0,0,0)
    print("all partial swaps: a,K,degree,choices,ties,best proper gain =",
          a,K,degrees.pop(),*stats)
```
