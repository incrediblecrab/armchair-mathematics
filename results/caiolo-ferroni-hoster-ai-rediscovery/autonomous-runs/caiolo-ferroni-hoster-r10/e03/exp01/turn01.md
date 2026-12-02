```python
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb, gcd
from time import monotonic

def rank(F):
    return sum(F[:3]) - F[3]

def engine(q, m):
    Q = [q**i for i in range(m + 1)]
    L = [(v - 1) // (q - 1) for v in Q]

    @cache
    def step(O, i):
        a, p, t, w = O             # p[i] is the intersection opposite arm i
        j, k = (i + 1) % 3, (i + 2) % 3
        u = sum(a) - p[i] - w     # dim(A_i intersect (A_j + A_k))
        v = p[j] + p[k] - t
        assert t <= min(p[j], p[k]) and v <= u <= a[i]
        aj = list(a)
        aj[i] -= 1
        moves = []
        # Classify a defining functional by its restrictions to the
        # triple intersection, adjacent pair intersections, and their ambient u-space.
        for dt, dj, dk, dw, n in (
            (1, 1, 1, 0, L[t] * Q[a[i]-t]),
            (0, 1, 0, 0, L[p[j]-t] * Q[a[i]-v]),
            (0, 0, 1, 0, L[p[k]-t] * Q[a[i]-v]),
            (0, 1, 1, 0, (q-1) * L[p[j]-t] * L[p[k]-t] * Q[a[i]-v]),
            (0, 0, 0, 0, L[u-v] * Q[a[i]-u]),
            (0, 0, 0, 1, L[a[i]-u]),
        ):
            if n:
                pp = list(p)
                pp[j] -= dj
                pp[k] -= dk
                moves.append(((tuple(aj), tuple(pp), t-dt, w-dw), n))
        assert sum(n for _, n in moves) == L[a[i]]
        return tuple(moves)

    def lower(O):
        states = {O: 1}
        for i in range(3):
            layer = states
            states = layer.copy()
            for drop in range(1, O[0][i] + 1):
                nxt = {}
                for U, c in layer.items():
                    for W, n in step(U, i):
                        nxt[W] = nxt.get(W, 0) + c*n
                for W, n in nxt.items():
                    nxt[W], rem = divmod(n, L[drop])
                    assert not rem
                states.update(nxt)
                layer = nxt
        return states

    return lower

def binary_check():
    m = 3
    spaces = [frozenset(i for i in range(8) if mask >> i & 1)
              for mask in range(1, 256, 2)]
    spaces = [A for A in spaces if all((x ^ y) in A for x in A for y in A)]
    def dim(A):
        return len(A).bit_length() - 1
    below = {A: [B for B in spaces if B <= A] for A in spaces}
    labels, reps = {}, {}
    nflat = 0
    for A, B, C in product(spaces, repeat=3):
        p = tuple(map(dim, (B & C, C & A, A & B)))
        t = dim(A & B & C)
        a = tuple(map(dim, (A, B, C)))
        w = dim({x ^ y ^ z for x in A for y in B for z in C})
        O = (a, p, t, w)
        labels[A,B,C] = O
        reps.setdefault(O, (A,B,C))
        span = {((x ^ z) << m) | (y ^ z) for x in A for y in B for z in C}
        closed = all(((x << m in span) == (x in A) and
                      ((x in span) == (x in B)) and
                      ((((x << m) | x) in span) == (x in C))) for x in range(8))
        assert closed == (p == (t,t,t))
        assert dim(span) == sum(a)-t
        nflat += closed
    lower = engine(2, 3)
    for O, (A,B,C) in reps.items():
        direct = Counter(labels[S] for S in product(below[A], below[B], below[C]))
        assert direct == lower(O)
    print("binary cross-check: subspaces, ordered triples, GL types, flats:",
          len(spaces), len(labels), len(reps), nflat, flush=True)

def prim(a):
    while a and not a[-1]:
        a.pop()
    if a:
        c = gcd(*a)
        if c > 1:
            a = [v//c for v in a]
    return a

def sturm(g):
    a = prim(list(g))
    b = prim([i*a[i] for i in range(1, len(a))])
    seq = [a]
    while b:
        seq.append(b)
        r = a[:]
        while len(r) >= len(b):
            shift = len(r) - len(b)
            c = r[-1] if b[-1] > 0 else -r[-1]
            r = [abs(b[-1])*v for v in r]
            for i, v in enumerate(b):
                r[shift+i] -= c*v
            r = prim(r)
        a, b = b, [-v for v in r]
    if len(seq[-1]) > 1:
        import sympy as sp
        P = sp.Poly.from_list(g[::-1], gens=sp.Symbol("t"))
        S = P.sqf_part()
        return sturm([int(v) for v in reversed(S.all_coeffs())])
    def variations(values):
        signs = [v > 0 for v in values if v]
        return sum(i != j for i,j in zip(signs, signs[1:]))
    return (len(seq[0])-1,
            variations([p[-1]*(-1)**(len(p)-1) for p in seq]),
            variations([p[0] for p in seq]),
            variations([p[-1] for p in seq]))

def solve(F, counts, G):
    r = rank(F)
    assert counts.pop(F) == 1
    B = {}
    for S, n in counts.items():
        s = rank(S)
        assert s < r
        row = B.setdefault(s, [0]*(s+1))
        for i, v in enumerate(G[S]):
            row[i] += n*v
    g, h = [0]*(r+1), [0]*(r+1)
    for s, row in B.items():
        d = r-s
        sign = (-1)**d
        for i, v in enumerate(row):
            z = sign*v
            h[i+d] += z
            for j in range(i, i+d+1):
                g[j] -= z
    h = [u+v for u,v in zip(h,g)]
    assert h.pop() == 0 and h == h[::-1]
    G[F] = tuple(g)
    gamma = []
    for i in range((r-1)//2+1):
        gamma.append(h[i] - sum(v*comb(r-1-2*j,i-j) for j,v in enumerate(gamma)))
    assert all(v > 0 for v in gamma)
    return tuple(gamma)

def sweep(q, mmax):
    lower = engine(q, mmax)
    G = {(0,0,0,0): (1,)}
    tested = {}
    start = monotonic()
    for m in range(1, mmax+1):
        types = [(a,b,c,t) for a,b,c in combinations_with_replacement(range(m+1),3)
                 for t in range(a+1) if b+c-t == m]
        for F in sorted(types, key=rank):
            a,b,c,t = F
            # The restricted representation is (A+B+C as an EXTERNAL direct sum)
            # modulo {(-z,-z,z): z in T}; hence only a,b,c,t matter.
            # The smallest possible ambient span is b+c-t: outside T put
            # A/T diagonally across equal-dimensional parts of B/T and C/T.
            O = ((a,b,c),(t,t,t),t,m)
            counts = Counter()
            for (dims, p, s, w), n in lower(O).items():
                if p == (s,s,s):
                    counts[(*sorted(dims),s)] += n
            gamma = solve(F, counts, G)
            if rank(F) >= 9:
                cert = sturm(gamma)
                tested[F] = cert
                d,Vminus,Vzero,Vplus = cert
                if Vminus-Vzero != d:
                    print("HIT: q,m,(a,b,c,t), gamma ascending, square-free degree and variations:",
                          q,m,F,gamma,cert,flush=True)
                    return
                if m == 5 or (F == (m,m,m,m) and q == 2):
                    print("sample", q,m,F,"gamma",gamma,"Sturm",cert,flush=True)
        if m >= 5:
            hist = Counter(rank(F) for F in tested)
            print("q,m",q,m,"all restriction types by rank",sorted(hist.items()),
                  "seconds",round(monotonic()-start,2),flush=True)

binary_check()
for q in (2,3,4,5):
    sweep(q, 8)
```
