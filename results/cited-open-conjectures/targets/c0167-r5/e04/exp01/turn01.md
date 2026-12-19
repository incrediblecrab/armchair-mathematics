```python
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, permutations
from math import gcd

pairs = ((0, 1), (0, 2), (1, 2))
even = sum(1 << m for m in range(8) if m.bit_count() % 2 == 0)
odd = 255 ^ even
locked = [s for s in range(1, 256) if s & even != even and s & odd != odd]
locked_set = set(locked)
masks = {s: [m for m in range(8) if s >> m & 1] for s in locked}
cols = {s: tuple(sum(m >> i & 1 for m in masks[s]) for i in range(3)) for s in locked}
over = {s: tuple(sum((m >> i & 1) * (m >> j & 1) for m in masks[s])
                 for i, j in pairs) for s in locked}
union = {s: sum(1 << i for i in range(3) if cols[s][i]) for s in locked}

@lru_cache(None)
def connected(a, b, join):
    adj = [set() for _ in range(5)]
    edges = [(side, 2+i) for side, u in enumerate((a, b))
             for i in range(3) if u >> i & 1]
    edges += [(2+i, 2+j) for k, (i, j) in enumerate(pairs) if join >> k & 1]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    seen, todo = {0}, [0]
    while todo:
        for j in adj[todo.pop()] - seen:
            seen.add(j)
            todo.append(j)
    return len(seen) == 5

def symmetries(join):
    result = []
    edges = {p for k, p in enumerate(pairs) if join >> k & 1}
    for perm in permutations(range(3)):
        if {tuple(sorted((perm[i], perm[j]))) for i, j in edges} != edges:
            continue
        mp = [sum(1 << perm[i] for i in range(3) if m >> i & 1) for m in range(8)]
        result.append({s: sum(1 << mp[m] for m in masks[s]) for s in locked})
    return result

def inertia5(M):
    pos = 0
    while len(M) > 3:
        n = len(M)
        i = next((k for k in range(n) if M[k][k]), None)
        if i is None:
            ij = next(((a, b) for a in range(n) for b in range(a) if M[a][b]), None)
            if ij is None:
                return pos, n
            i, j = ij
            M[i][i] = 2*M[i][j]
            for k in range(n):
                if k != i:
                    M[i][k] = M[k][i] = M[i][k] + M[j][k]
        d = M[i][i]
        sign = 1 if d > 0 else -1
        pos += d > 0
        ix = [k for k in range(n) if k != i]
        M = [[sign*(d*M[a][b] - M[a][i]*M[i][b]) for b in ix] for a in ix]
    a, d, e = M[0]
    _, b, f = M[1]
    c = M[2][2]
    coeff = (1, -(a+b+c), a*b+a*c+b*c-d*d-e*e-f*f,
             -(a*b*c+2*d*e*f-a*f*f-b*e*e-c*d*d))
    signs = [v > 0 for v in coeff if v]
    null = next(k for k, v in enumerate(reversed(coeff)) if v)
    return pos + sum(x != y for x, y in zip(signs, signs[1:])), null

def instance(s, z, join, copies, h):
    q, p = copies*len(masks[s]), copies*len(masks[z])
    a, b = [tuple(copies*x for x in cols[k]) for k in (s, z)]
    ov = [copies*(x+y) for x, y in zip(over[s], over[z])]
    jbits = [join >> i & 1 for i in range(3)]
    m = (q*(q-1)+p*(p-1))//2 + h*(sum(a)+sum(b)) + h*h*sum(jbits)

    def at(u, v=1):
        # Inertia at x=u/v >= 0. Border the two rank-one clique terms
        # with -I_2, then eliminate the clique block -(1+x)I.
        g = gcd(u, v)
        u, v = u//g, v//g
        w = h*v*v
        D = [w*(a[i]+b[i])-u*(u+v) for i in range(3)]
        F = [w*ov[i]+h*v*(u+v)*jbits[i] for i in range(3)]
        A, B = [tuple(w*x for x in row) for row in (a, b)]
        M = [[h*v*((q-1)*v-u), 0, *A],
             [0, h*v*((p-1)*v-u), *B],
             [A[0], B[0], D[0], F[0], F[1]],
             [A[1], B[1], F[0], D[1], F[2]],
             [A[2], B[2], F[1], F[2], D[2]]]
        pos, zero = inertia5(M)
        return pos, zero + (3*(h-1) if u == 0 else 0)

    return at, m, q, p

def product_sign(at, m, q, p, h):
    # Return the exact sign of m-L(t+1), or '?' if isolation is insufficient.
    def compare_t(u, v):
        if u < 0:
            return 1  # two nonadjacent clique representatives imply t >= 0
        pos, zero = at(u, v)
        return 1 if pos >= 2 else (0 if pos+zero >= 2 else -1)

    lo, hi, den = max(q-1, p-1), q+p+3*h, 1
    # Strict initial bounds: each clique is proper in the connected graph.
    for step in range(65):
        if compare_t(m*den-hi, hi) <= 0:
            return '+'
        if lo and step % 4 == 0 and compare_t(m*den-lo, lo) >= 0:
            return '-'
        mid = lo+hi
        pos, zero = at(mid, 2*den)
        if pos:
            lo, hi = mid, 2*hi
        elif zero:
            c = compare_t(2*den*m-mid, mid)
            return {-1: '+', 0: '0', 1: '-'}[c]
        else:
            lo, hi = 2*lo, mid
        den *= 2
    return '?'

# A support is printed as an eight-bit hex number: bit m means mask m
# occurs. Each profile is (copies of every occupied mask, size of every port).
profiles = ((1, 1), (2, 1), (1, 2), (2, 2), (8, 1), (8, 4))
print("nonempty locked one-clique supports:", len(locked))
for join in (0, 1, 3, 7):
    aut = symmetries(join)
    def canon(s, z):
        return min((min(f[s], f[z]), max(f[s], f[z])) for f in aut)

    stats = {profile: Counter() for profile in profiles}
    survivors, flagged = set(), []
    for s, z in combinations_with_replacement(locked, 2):
        if (s, z) != canon(s, z) or not connected(union[s], union[z], join):
            continue
        for copies, h in profiles:
            at, m, q, p = instance(s, z, join, copies, h)
            pos, zero = at(1)
            row = stats[copies, h]
            if pos+zero >= 3:
                row['lambda3>1' if pos >= 3 else 'lambda3=1'] += 1
                if (copies, h) == (1, 1):
                    break  # interlacing excludes every multiplicity
                continue
            if (copies, h) == (1, 1):
                survivors.add((s, z))
            sign = product_sign(at, m, q, p, h)
            row['survives; product gap '+sign] += 1
            if sign != '+':
                flagged.append((f'{s:02x}', f'{z:02x}', copies, h, m, sign))

    maximal = []
    for s, z in sorted(survivors):
        extensions = [(x | (1 << k), y) for x, y in ((s, z), (z, s))
                      for k in range(8) if not (x >> k & 1)
                      and (x | (1 << k)) in locked_set]
        if not any(canon(x, y) in survivors for x, y in extensions):
            maximal.append(f'{s:02x}:{z:02x}')
    print("\njoin", join, "(bits in order 01,02,12); counts modulo its symmetries and side swap")
    for profile, row in stats.items():
        print(profile, dict(row))
    print("maximal surviving supports:", len(maximal), " ".join(maximal))
    print("nonpositive or unresolved product gaps:", len(flagged), flagged[:20], flush=True)
```
