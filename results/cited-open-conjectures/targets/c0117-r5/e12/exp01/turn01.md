```python
from math import comb, factorial, isqrt

m = 257
F = factorial(m)
H = isqrt(4*m - 1)
B = m - 2 + H
C = H + 1

# For z=K/c, binom(t+s,s)*z**t <= (1-z)**(-s-1) = c**(s+1).
# Also (1+1/K)**K >= 2. Thus this uniform cutoff needs no search.
X = F * C**(2*B + C*C)
uniform = max(4*m, H * (X-1).bit_length())

# Compare (c/K)**(2*n) to an exact rational using outward-rounded
# integer bounds scaled by Q. Fall back to the full integers on overlap.
Q = 1 << 96
def ceildiv(x, y):
    return -(-x // y)

def passes(n, b, K):
    c = K+1
    s = c*c-1
    target = F * c**(2*b) * comb(n-b+s, s)
    vl = vh = Q
    pl = Q*c*c // (K*K)
    ph = ceildiv(Q*c*c, K*K)
    a = n
    while a:
        if a & 1:
            vl, vh = vl*pl//Q, ceildiv(vh*ph, Q)
        a >>= 1
        if a:
            pl, ph = pl*pl//Q, ceildiv(ph*ph, Q)
    if (b-1)*vl >= Q*target:
        return True
    if (b-1)*vh < Q*target:
        return False
    return (b-1)*c**(2*n) >= target*K**(2*n)

def scaled_ratio(n, b, K, scale):
    c = K+1
    s = c*c-1
    return scale*(b-1)*c**(2*(n-b)) // (F*K**(2*n)*comb(n-b+s, s))

rows = []
for d in range(13, B+2):
    b = d-1
    K = min(b-1, H)
    c = K+1
    turn = max(4*m, b-1 + ceildiv(K*K*(c*c-1), c*c-K*K))
    assert not passes(4*m, b, K) and not passes(turn, b, K)
    lo, hi = turn, uniform
    assert passes(hi, b, K)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if passes(mid, b, K):
            hi = mid
        else:
            lo = mid
    assert not passes(hi-1, b, K) and passes(hi, b, K)
    rows.append((d, K, turn, hi))

print("m,H,B,C,uniform:", m, H, B, C, uniform)
print("panels, strictly increasing cutoffs, remaining (d,n) pairs with 4m<=n<cutoff:",
      len(rows), all(x[3] < y[3] for x,y in zip(rows, rows[1:])),
      sum(x[3]-4*m for x in rows))
print("first degree in each row followed by its consecutive degree-specific cutoffs:")
for start in range(0, len(rows), 12):
    print(rows[start][0], ":", *(r[3] for r in rows[start:start+12]))
print("d,K,turn,N,floor(10^9*ratio(N-1)),floor(10^9*ratio(N)):")
for d,K,turn,N in rows:
    if d in (13, 33, 34, 35, 128, 256, 288):
        print(d, K, turn, N, *(scaled_ratio(n, d-1, K, 10**9) for n in (N-1, N)))
```
