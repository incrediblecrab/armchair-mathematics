```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, prod

P = 998244353

def words(k):
    m = 1 << k
    def visit(w, suffix, used):
        if len(w) == m + k - 1:
            if suffix == 0:
                yield w
            return
        for bit in (0, 1):
            edge = 2 * suffix + bit
            if not (used >> edge) & 1:
                yield from visit(w + str(bit), edge % (m // 2), used | (1 << edge))
    return list(visit("0" * k, 0, 1))

def unrooted_code(w, L):
    g = [[] for _ in w]
    def join(u, v):
        g[u].append(v)
        g[v].append(u)
    for i, bit in enumerate(w):
        if i:
            join(i - 1, i)
        if bit == "1":
            u = i
            for _ in range(L):
                v = len(g)
                g.append([])
                join(u, v)
                u = v
    deg = list(map(len, g))
    leaves = [v for v, d in enumerate(deg) if d == 1]
    left = len(g)
    while left > 2:
        left -= len(leaves)
        nxt = []
        for v in leaves:
            for u in g[v]:
                deg[u] -= 1
                if deg[u] == 1:
                    nxt.append(u)
        leaves = nxt
    def root(v, p):
        return "(" + "".join(sorted(root(u, v) for u in g[v] if u != p)) + ")"
    if left == 1:
        return (root(leaves[0], -1),)
    a, b = leaves
    return tuple(sorted((root(a, b), root(b, a))))

def common_prefix(a, b):
    return next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))

def residues(ws, L, n, q):
    inv = [0] + [pow((1 - pow(q, j, P)) % P, -1, P) for j in range(1, n + 1)]
    def complement(f):
        return [sum(v * t for v, t in zip(f, inv)) % P] + [-v % P for v in f[1:]]
    arm = [1]
    for _ in range(L):
        arm = complement([0] + arm)
    stack, prev, out = [[1]], "", {}
    for w in ws:
        i = common_prefix(prev, w)
        del stack[i+1:]
        for bit in w[i:]:
            h = stack[-1]
            if bit == "0":
                f = [0] + h
            else:
                f = [0] * (len(h) + len(arm))
                for a, v in enumerate(arm, 1):
                    for j, u in enumerate(h):
                        f[a+j] += v * u
            stack.append(complement(f))
        out[w] = stack[-1][0]
        prev = w
    return out

def taylor(ws, L, n, R):
    # t=1-q=2x. Evaluate at x=X, packing an exact Taylor prefix into an integer.
    # D clears the odd denominators up to R: binom(m,i+1)/m=binom(m-1,i)/(i+1),
    # and v_p(i+1)<=i/(p-1). The initial component factor 1/m costs m-1 degrees.
    primes = [p for p in range(3, R + 2, 2) if all(p % j for j in range(2, int(p**0.5)+1))]
    D = prod(p ** (R // (p-1)) for p in primes)
    # On |t|=1/(4(R+1)), |t/(1-(1-t)^m)| <= 1 for m<=R+1.
    # Hence |[x^r] normalized S| <= (2*n+8*(R+1))^r for r<=R.
    bits = (2 * D * (2*n + 8*(R+1))**R).bit_length() + 1
    X = 1 << bits
    t = 2 * X
    mod = 1 << (bits * (R+1))
    mask = mod - 1

    U = [0]
    for m in range(1, R+2):
        den = (1 - (1-t)**m) // t
        twos = m & -m
        assert den % twos == 0 and (den // twos) % 2 == 1
        U.append(((-t)**(m-1) // twos) * pow(den // twos, -1, mod) & mask)

    # U[m] is the signed normalized factor for one retained m-vertex component.
    path = [1]
    for h in range(1, L+1):
        path.append(sum(U[s] * path[h-s] for s in range(1, h+1)) & mask)
    tail = [[1]]
    for d in range(1, R+2):
        old = tail[-1]
        tail.append([sum(old[b-a] * path[L-a] for a in range(L+1) if 0 <= b-a < len(old)) & mask
                     for b in range(min(L*d, R)+1)])

    # A retained spine interval with s sites and d arms has b additional
    # vertices in its spine component; all detached arm suffixes are independent.
    W = [None]
    for s in range(1, R+2):
        W.append([sum(U[s+b]*v for b, v in enumerate(tail[d][:R+2-s])) & mask
                  for d in range(s+1)])
    out, prev, dp = {}, "", [1]
    for w in sorted(ws):
        i = common_prefix(prev, w)
        del dp[i+1:]
        ones = [0]
        for c in w:
            ones.append(ones[-1] + (c == "1"))
        for j in range(i+1, len(w)+1):
            dp.append(sum(dp[j-s] * W[s][ones[j]-ones[j-s]]
                          for s in range(1, min(R+1, j)+1)) & mask)
        out[w] = dp[-1]
        assert (dp[-1] - (1-(n-1)*X)) % (X*X) == 0
        prev = w
    return out, bits, D

for k in (4, 5):
    raw = words(k)
    assert len(set(raw)) == len(raw) == {4:16, 5:2048}[k]
    for j in range(1, k+1):
        def counts(w):
            return Counter(w[i:i+j] for i in range(len(w)-j+1))
        expected = counts(raw[0])
        assert all(counts(w) == expected for w in raw)
    for L in (2, 3):
        reps = {}
        for w in raw:
            reps.setdefault(unrooted_code(w, L), w)
        ws = sorted(reps.values())
        n = len(ws[0]) + L * ws[0].count("1")
        A, B = (residues(ws, L, n, q) for q in (3, 9))
        paired = Counter((A[w], B[w]) for w in ws)
        print("k,L,n,cycles,codes,distinct@3,distinct@9,distinct pairs:",
              k, L, n, len(raw), len(ws), len(set(A.values())), len(set(B.values())), len(paired), flush=True)
        for key, count in paired.items():
            if count > 1:
                print("modular tie", key, [w for w in ws if (A[w], B[w]) == key])
        groups, start, latest = [ws], 0, None
        print("Taylor rows: degree, classes through degree, classes split here, pairs first split here, pairs left")
        for R in (14, 22, 32, 48):
            if not groups:
                break
            values, bits, D = taylor([w for g in groups for w in g], L, n, R)
            for r in range(start, R+1):
                mask = (1 << (bits*(r+1))) - 1
                remaining, lost, splits = [], 0, 0
                for g in groups:
                    buckets = defaultdict(list)
                    for w in g:
                        buckets[values[w] & mask].append(w)
                    subs = list(buckets.values())
                    if len(subs) > 1:
                        splits += 1
                        lost += comb(len(g), 2) - sum(comb(len(h), 2) for h in subs)
                        a, b = subs[0][0], subs[1][0]
                        v = (((values[a]-values[b])*D) & mask) >> (bits*r)
                        if v >= 1 << (bits-1):
                            v -= 1 << bits
                        latest = (r, a, b, str(Fraction(v, D*(1 << r))), (A[a], B[a]), (A[b], B[b]))
                    remaining.extend(h for h in subs if len(h) > 1)
                groups = remaining
                if splits:
                    assert r >= k+2
                    left = sum(comb(len(g), 2) for g in groups)
                    print(r, len(ws)-sum(len(g)-1 for g in groups), splits, lost, left)
                if not groups:
                    break
            start = R+1
        print("latest witness: degree, linear words, [t^degree](N_a-N_b), residues of a,b:", latest)
        print("unresolved Taylor classes:", [len(g) for g in groups], flush=True)
```
