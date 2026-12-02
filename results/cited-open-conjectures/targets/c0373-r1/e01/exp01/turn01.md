```python
from math import comb, factorial, isqrt
from sympy import integer_nthroot, prevprime
import numpy as np
import sys

sys.set_int_max_str_digits(0)
N, K = 400, 56
D = N + K
S = 10**12
B = 10**9

# Enclose each window endpoint between rationals, and verify that both
# enclosures give the same integer window.
def ceildiv(a, b):
    return -((-a) // b)

windows = {}
positions = []
for n in range(129, N + 1):
    s = isqrt(n * S**2)
    h = int(integer_nthroot(n * S**6, 6)[0])
    lo = ceildiv(2*s - 4*(h+1), S)
    hi = (2*(s+1) + 4*(h+1)) // S
    assert lo == ceildiv(2*(s+1) - 4*h, S)
    assert hi == (2*s + 4*h) // S
    assert 1 <= lo-4 <= hi+4 <= K
    windows[n] = lo, hi
    positions.extend((k, n) for k in range(lo-4, hi+5))

ks, ns = np.array(positions, dtype=np.intp).T
facts = [factorial(n) for n in range(D+1)]
cat = [comb(2*n, n)//(n+1) for n in range(N+1)]
j = np.arange(1, D+1, dtype=np.int64)

def inv_series(f, d, p):
    assert f[0] == 1
    g = np.ones(1, dtype=np.int64)
    while len(g) < d:
        m = len(g)
        e = min(2*m, d)
        err = np.convolve(f[:e], g)[m:e] % p
        correction = -np.convolve(g, err)[:e-m] % p
        g = np.concatenate((g, correction))
    return g

values = [0] * len(positions)
M, p, prime_count = 1, 2**26, 0
while M <= facts[N]:
    p = int(prevprime(p))
    assert p > D and (D+1)*(p-1)**2 < 2**63
    fm = np.array([a % p for a in facts], dtype=np.int64)
    fm2 = fm[:N+1]**2 % p
    ifm = np.empty(D+1, dtype=np.int64)
    ifm[D] = pow(int(fm[D]), -1, p)
    for i in range(D, 0, -1):
        ifm[i-1] = ifm[i]*i % p

    prev = np.zeros(D+1, dtype=np.int64)
    prev[0] = 1
    cur = ifm**2 % p
    tab = np.zeros((K+1, N+1), dtype=np.int64)
    tab[1, 1:] = 1
    for k in range(1, K):
        d = len(cur)-1
        der = j[:d]*cur[1:] % p
        tder_der = j[:d]*der % p
        num = np.convolve(cur[:d], tder_der)[:d] % p
        num[1:] -= np.convolve(der[:-1], der[:-1])[:d-1] % p
        num %= p
        nxt = num if k == 1 else np.convolve(num, inv_series(prev, d, p))[:d] % p
        tab[k+1] = ((nxt[:N+1] - cur[:N+1]) % p)*fm2 % p
        assert tab[k+1, k+1] == 1
        prev, cur = cur, nxt

    assert tab[2].tolist() == [(a-1) % p for a in cat]
    assert tab[1:11, 10].tolist() == [1,16795,569794,1604098,1100902,296326,38281,2521,81,1]
    invM = pow(M, -1, p)
    residues = tab[ks, ns].tolist()
    values = [a + M*(((b-a) % p)*invM % p) for a, b in zip(values, residues)]
    M *= p
    prime_count += 1

print("CRT primes, product bits, 400! bits:", prime_count, M.bit_length(), facts[N].bit_length())
signs = {r: [0, 0, 0] for r in (2, 3, 4)}  # negative, zero, positive
mins = {}
first_bad = None
offset = 0
for n, (lo, hi) in windows.items():
    width = hi-lo+9
    raw = values[offset:offset+width]
    offset += width
    assert min(raw) > 0 and sum(raw) <= facts[n]
    row, start = raw, lo-4
    for r in range(1, 5):
        nxt = []
        for i in range(1, len(row)-1):
            u, v, w = row[i-1:i+2]
            sq = v*v
            z = sq-u*w
            nxt.append(z)
            k = start+i
            if r < 2 or not lo <= k <= hi:
                continue
            if r == 2 and k == lo:
                a,b,c,d,e = raw[k-(lo-4)-2:k-(lo-4)+3]
                assert z == c*(c*(c*c-b*d)-b*(d*c-b*e)+a*(d*d-c*e))
            signs[r][(z > 0)-(z < 0)+1] += 1
            if z < 0 and first_bad is None:
                first_bad = (n, k, r, raw[k-(lo-4)-r:k-(lo-4)+r+1], u, v, w)
            if sq:
                group = (129,200) if n <= 200 else (201,300) if n <= 300 else (301,400)
                key = (r, group)
                item = (B*z//sq, n, k)
                if key not in mins or item < mins[key]:
                    mins[key] = item
        row, start = nxt, start+1

assert offset == len(values)
expected = sum(hi-lo+1 for lo, hi in windows.values())
assert all(sum(counts) == expected for counts in signs.values())
print("window pairs:", expected, "sign counts (-,0,+):", signs)
print("minimum floor(10^9*(v^2-u*w)/v^2), with attaining (n,k):")
for key, item in sorted(mins.items()):
    print(key, item)
if first_bad is None:
    print("NO NEGATIVE ENTRY in the specified window and orders.")
else:
    n,k,r,base,u,v,w = first_bad
    print("COUNTEREXAMPLE n,k,r:", n,k,r)
    print("P[n,k-r:k+r inclusive]:", base)
    print("preceding triple:", u,v,w)
    print("v^2-u*w:", v*v-u*w)
```
