```python
from math import comb
from itertools import product

def tail(m, r):
    term = total = 1
    for i in range(1, r + 1):
        term = term * (m - i + 1) // i
        total += term
    return total

def counts(k):
    m = 4*k - 1
    L, N, d = tail(m, k-1), comb(m, k), comb(m-k, k)
    U = L + N
    cells = (L*U, (L+1)**2, (U-d)**2, U*L)
    P = (L+U)**2
    added, lost = 2*L+1, d*(2*U-d)
    assert P - sum(cells) == lost - added == 2*L*(d-1) + d*(2*N-d) - 1
    return cells, P, added, lost

def errors(k, trace, zero_side):
    m, J = 4*k-1, (1 << k)-1
    if zero_side and trace in (1, 2):
        trace ^= 3
    return [e for e in range(1 << m)
            if e.bit_count() < k or
            (e.bit_count() == k and
             (trace == 3 or (trace == 1 and e == J)
              or (trace == 2 and e & J)))]

for k in range(1, 5):
    m, t = 4*k-1, 2*k
    H = [errors(k, s, False) for s in range(4)]
    O = [errors(k, 3 ^ s, True) for s in range(4)]
    cells, P, added, lost = counts(k)
    assert tuple(len(H[s])*len(O[s]) for s in range(4)) == cells
    # The opposite private block can contribute zero to either minimum:
    # the empty error set is allowed in every fibre.
    min1 = min(m - max((a | b).bit_count() for a in H[s] for b in H[u])
               + (s & u).bit_count() for s, u in product(range(4), repeat=2))
    min0 = min(m - max((a | b).bit_count() for a in O[s] for b in O[u])
               + (3 ^ (s | u)).bit_count() for s, u in product(range(4), repeat=2))
    assert (min1, min0) == (t, t)
    print("k, trace counts [00,01,10,11], F, product, added, lost, minima:",
          k, cells, sum(cells), P, added, lost, (min1, min0))
    if k <= 2:
        mask = (1 << m)-1
        F = {(mask ^ h) | (s << m) | (o << (m+2))
             for s in range(4) for h in H[s] for o in O[s]}
        balanced = {x for x in range(1 << (8*k))
                    if (mask ^ (x & mask)).bit_count() + (1-((x >> (m+1)) & 1)) <= k
                    and (x >> (m+2)).bit_count() + ((x >> m) & 1) <= k}
        assert (len(F-balanced), len(balanced-F)) == (added, lost)
        assert min((x & y).bit_count() for x in F for y in F) == t
        assert max((x | y).bit_count() for x in F for y in F) == 8*k-t

for k in range(1, 129):
    n, t = 8*k, 2*k
    K = {}
    for m in range(t, n-t+1):
        K[m] = 2*K[m-1] if (m-t) % 2 else tail(m, (m-t)//2)
    values = {m: K[m]*K[n-m] for m in K}
    best = max(values.values())
    cells, P, _, _ = counts(k)
    assert best == P > sum(cells)
    assert [m for m in values if values[m] == best] == [4*k]
print("All splits at k=1..128: unique maximizing dimension 4k; strict deficit every time.")

for k in (8, 32, 128, 512, 2048):
    cells, P, _, _ = counts(k)
    D = P - sum(cells)
    # Exact floors; consecutive grid points enclose each scaled relative deficit.
    floor_scaled = D * 1024**k * 10**9 // (P * 729**k)
    print("k, floor[10^9 (D/P)(1024/729)^k]:", k, floor_scaled)
```
