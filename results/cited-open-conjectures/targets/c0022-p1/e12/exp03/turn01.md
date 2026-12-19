```python
from collections import Counter, deque
from fractions import Fraction as F
from itertools import chain, combinations

for s, preferred in [(4, 0x13), (8, 0x11d), (12, 0x1053), (16, 0x1100b)]:
    q = 1 << s
    N = q - 1
    for poly in chain([preferred], range(q + 1, 2*q, 2)):
        powers, x = [], 1
        while True:
            powers.append(x)
            x <<= 1
            if x & q:
                x ^= poly
            if x == 1:
                break
        if len(powers) == N:
            break
    log = [-1]*q
    for i, x in enumerate(powers):
        log[x] = i
    cube = [0] + [powers[3*log[x] % N] for x in range(1, q)]

    def trace_basis(x):
        t = 0
        for _ in range(s):
            t ^= x
            x = powers[2*log[x] % N]
        assert t in (0, 1)
        return t

    trace_mask = sum(trace_basis(1 << i) << i for i in range(s))
    def tr(x):
        return (x & trace_mask).bit_count() % 2

    # n[c] counts unordered triples {a,b,a+b} with ab(a+b)=v
    # for any fixed v in cube class c: write b=ra and solve a^3 r(r+1)=v.
    n = [sum(tr(z) == 0 for z in powers[c::3]) for c in range(3)]
    walsh = [6*t - q + 2 for t in n]
    def W(b):
        return walsh[log[b] % 3] if b else q

    # A weight-5 dual support through {1,r}, extended by 0, is two triples
    # with the same sum and cube-sum. Translate by 1+r to make the sums zero.
    lam = {r: n[(log[r] + log[r ^ 1]) % 3] - 1 for r in range(2, q)}
    M, rem = divmod(N * sum(lam.values()), 20)
    assert rem == 0
    rho, rem = divmod(5*M, N)
    assert rem == 0
    pair_examples = {}
    for r, count in lam.items():
        pair_examples.setdefault(count, (r, 1 - F(4*(rho-count), M)))

    # Leader A={x != 0 : Tr(x^3)=0}. For each ratio r, K[r] counts
    # ordered pairs (x,rx) in A, by the two trace-zero indicators.
    L = (q + W(1))//2 - 1
    K = {r: (q + 2*W(1) + W(1 ^ cube[r]))//4 - 1 for r in lam}
    assert sum(K.values()) == L*(L-1)
    mu = F(5*L, N)
    nu = F(sum(K[r]*lam[r] for r in lam), M)
    P = {L: F(1), L-1: 1-mu/L, L-2: 1-2*mu/L+2*nu/(L*(L-1))}
    margins = [L*(F((L-2)**2, i*i)*P[i] - P[L-2]) for i in (L, L-1)]
    print(f"s={s}, poly={poly:#x}, N={N}, theta1={N-10}, M={M}, L={L}")
    print("  pair incidence -> (r, normalized projector at {1,r}):",
          {k: (r, str(u)) for k, (r, u) in pair_examples.items()})
    print("  mu, nu, L*G_L, L*G_(L-1):", *(str(x) for x in (mu, nu, *margins)))

    if s > 8:
        continue

    # Independently enumerate the primal code and every weight-5 dual support.
    cols = [x | (cube[x] << s) for x in range(q)]
    words = [0]
    for i in range(2*s):
        row = sum(1 << (x-1) for x in range(1, q) if (cols[x] >> i) & 1)
        words += [w ^ row for w in words]
    assert len(set(words)) == q*q
    delta = min(w.bit_count() for w in words if w)
    minwords = [w for w in words if w.bit_count() == delta]
    assert N-max(w.bit_count() for w in words) == L
    points = range(1, q)
    pairs = {cols[x] ^ cols[y]: (x, y) for x, y in combinations(points, 2)}
    assert len(pairs) == N*(N-1)//2 and not set(pairs).intersection(cols)
    A = [int(x != 0 and tr(cube[x]) == 0) for x in range(q)]
    hist, incidences = Counter(), Counter()
    for x, y, z in combinations(points, 3):
        uv = pairs.get(cols[x] ^ cols[y] ^ cols[z])
        if uv is not None and z < uv[0]:
            u, v = uv
            hist[A[x]+A[y]+A[z]+A[u]+A[v]] += 1
            if x == 1:
                incidences.update((y, z, u, v))
    assert all(incidences[r] == lam[r] for r in lam)
    assert sum(hist.values()) == M and set(hist) <= {1, 3, 5}
    assert sum(h*(h-1)*v for h, v in hist.items()) == M*nu
    print("  direct dual intersection histogram:", sorted(hist.items()))

    # At j=delta/2 the leaders in one coset have disjoint supports. Besides
    # the given j-set, there is one for each minimum word containing it.
    j = delta//2
    def backward(B):
        return j*(1 + sum((B & w) == B for w in minwords))
    def first_bits(mask, size):
        B = 0
        while B.bit_count() < size:
            bit = mask & -mask
            B |= bit
            mask ^= bit
        return B
    covered = first_bits(min(minwords), j)
    if j >= 5:
        H = sum(1 << (powers[t*N//5]-1) for t in range(5))
        uncovered = H | first_bits(((1 << N)-1) ^ H, j-5)
    else:
        uncovered = next(B for x, y in combinations(points, 2)
                         if backward(B := (1 << (x-1)) | (1 << (y-1))) == j)
    print("  delta, #minimum words, shell:", delta, len(minwords), j)
    print("  (vertex mask, backward neighbors):",
          [(hex(B), backward(B)) for B in (uncovered, covered)])
    assert backward(uncovered) == j < backward(covered)

    if s == 4:
        def rep(z):
            return min(z ^ w for w in words)
        dist, todo = {0: 0}, deque([0])
        while todo:
            z = todo.popleft()
            for i in range(N):
                y = rep(z ^ (1 << i))
                if y not in dist:
                    dist[y] = dist[z] + 1
                    todo.append(y)
        print("  exhaustive BFS shell sizes:", sorted(Counter(dist.values()).items()))
```
