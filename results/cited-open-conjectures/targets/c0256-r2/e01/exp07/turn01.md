```python
from itertools import combinations_with_replacement
from math import gcd

k = 1
N = 2 ** (6*k + 2)
m = (N - 1) // 3
h = (m - 6) // 8  # largest admissible h; every smaller h gives a superset
uv = list(combinations_with_replacement(range(m + 1), 2))
full = (1 << len(uv)) - 1

# Bit i represents the endpoint pair uv[i]. M[t][r] tests membership
# simultaneously for all endpoint pairs, given t and x mod 3.
M = []
for t in range(m):
    F = [0, 0, 0]
    for i, (u, v) in enumerate(uv):
        F[int(t >= u) + int(t >= v)] |= 1 << i
    M.append([F[(r-1) % 3] | (F[(r-2) % 3] if t >= h else 0)
              for r in range(3)])

def make_A(d, b, u, v):
    A = set()
    for x in range(1, N):
        t = (d*x + b) % m
        r = (x - int(t >= u) - int(t >= v)) % 3
        if r == 1 or (r == 2 and t >= h):
            A.add(x)
    assert len(A) == 2*m - h
    return A

def check_cube(A):
    mask = sum(1 << x for x in A)
    doubled = mask | (mask << N)
    for a in sorted(A):
        D = mask & (doubled >> a)
        doubled_D = D | (D << N)
        ys = D
        while ys:
            low = ys & -ys
            y = low.bit_length() - 1
            hits = D & (doubled_D >> y)
            if hits:
                z = (hits & -hits).bit_length() - 1
                assert {a,y,z,(a+y)%N,(a+z)%N,(y+z)%N,(a+y+z)%N} <= A
                return a, y, z
            ys ^= low
    return None

orders = [1 << j for j in range(1, N.bit_length())]
layers = [[j*(N//q) for j in range(1, q, 2)] for q in orders]
survive = dict.fromkeys(orders, 0)
best, multiplicity, best_par = N, 0, None
tested = schur_rejected = 0

for d in range(1, m):
    if gcd(d, m) != 1:
        continue
    for b in range(m):
        P = [0] + [M[(d*x+b) % m][x % 3] for x in range(1, N)]
        live = full
        counts = [0] * N.bit_length()
        for q, layer in zip(orders, layers):
            for x in layer:
                w = P[x] & P[2*x % N] & P[3*x % N]
                live &= ~w
                # Bit-sliced exact number of diagonal cube witnesses x.
                j = 0
                while w:
                    counts[j], w = counts[j] ^ w, counts[j] & w
                    j += 1
            survive[q] += live.bit_count()
        tested += len(uv)
        winners = full
        score = 0
        for j in reversed(range(len(counts))):
            lower = winners & ~counts[j]
            if lower:
                winners = lower
            else:
                score += 1 << j
        if score < best:
            best, multiplicity = score, 0
            i = (winners & -winners).bit_length() - 1
            best_par = (d, b, *uv[i])
        if score == best:
            multiplicity += winners.bit_count()
        while live:
            low = live & -live
            u, v = uv[low.bit_length() - 1]
            A = make_A(d, b, u, v)
            assert not any(2*x % N in A and 3*x % N in A for x in A)
            if check_cube(A) is None:
                print("COUNTEREXAMPLE (k,d,b,u,v,h):", (k,d,b,u,v,h))
                print("size:", len(A), "bound:", 5*N//8,
                      "sum over a of ordered Schur triples in D_a: 0")
                raise SystemExit
            schur_rejected += 1
            live ^= low

A = make_A(*best_par)
xs = sorted(x for x in A if 2*x % N in A and 3*x % N in A)
assert len(xs) == best
print("N,m,h,size,bound:", N,m,h,len(A),5*N//8)
print("endpoint tuples tested at maximum h:", tested)
print("tuples surviving diagonal tests on each subgroup:", survive)
print("additional tuples rejected by Schur test:", schur_rejected)
print("minimum diagonal witness count:", best, "attaining tuples:", multiplicity)
print("minimizer (k,d,b,u,v,h):", (k,*best_par,h), "witnesses x:", xs)
```
