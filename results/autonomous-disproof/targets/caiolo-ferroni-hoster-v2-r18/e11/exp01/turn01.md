```python
from itertools import product, combinations
from collections import Counter, defaultdict
from functools import reduce
from fractions import Fraction
from math import comb, factorial, gcd
from time import monotonic

try:
    from gmpy2 import mpz, gcd as zgcd
except ImportError:
    mpz, zgcd = int, gcd

def geometry(q):
    pts = [v for v in product(range(q), repeat=4) if next((x for x in v if x), 0) == 1]
    n = len(pts)
    top = (1 << n) - 1
    planes = [sum(1 << i for i,v in enumerate(pts) if sum(x*y for x,y in zip(v,w)) % q == 0)
              for w in pts]
    lines = {u & v for u,v in combinations(planes, 2)}
    layers = [[0], [1 << i for i in range(n)], sorted(lines), planes, [top]]
    rk = {f:r for r,fs in enumerate(layers) for f in fs}
    L = sum(1 << i for i,v in enumerate(pts) if v[2:] == (0,0))
    R = sum(1 << i for i,v in enumerate(pts) if v[:2] == (0,0))
    assert L in lines and R in lines and L & R == 0
    ty = {f:(rk[f], (f & L).bit_count(), (f & R).bit_count()) for f in rk}
    types = sorted(set(ty.values()))
    idx = {f:types.index(t) for f,t in ty.items()}
    up = {f:[u for u in rk if f & u == f] for f in rk}
    pattern = {}
    for f in rk:
        c = Counter()
        for u in up[f]:
            for v in up[u]:
                d = rk[v]-rk[u]
                c[idx[v],idx[u]] += (-1)**d * q**(d*(d-1)//2)
        if idx[f] in pattern:
            assert pattern[idx[f]] == c
        else:
            pattern[idx[f]] = c

    # Independent check of H*(0)=T_N(0,1), by enumerating independent supports.
    hyper = [sum(1 << k for k,h in enumerate(planes) if (h >> i) & 1) for i in range(n)]
    weights = Counter()
    for k in range(5):
        for s in combinations(range(n), k):
            if k >= 3:
                common = reduce(int.__and__, (hyper[i] for i in s))
                if common.bit_count() != (q**(4-k)-1)//(q-1):
                    continue
            ell = sum((L >> i) & 1 for i in s)
            rr = sum((R >> i) & 1 for i in s)
            weights[ell,rr] += (-1)**k
    return types, pattern, weights

choose = [[comb(n,k) if k <= n else 0 for k in range(91)] for n in range(91)]

def gamma(q, a, b, geo):
    types, pattern, weights = geo
    sizes = [(q**d-1)//(q-1) + (a-1)*l + (b-1)*r for d,l,r in types]
    n, m = sizes[-1], len(types)
    rank = n-4
    edges = [[] for _ in types]
    for f,c in pattern.items():
        bydest = defaultdict(Counter)
        for (g,u),v in c.items():
            bydest[g][sizes[u]] += v
        edges[f] = [(g, [(s,v) for s,v in terms.items() if v]) for g,terms in bydest.items()]

    # Pack integer coefficient vectors. Each aggregate before cancellation has
    # coefficient magnitude <= 3^n 2^n n! (pairs C subset D, flag-h bound).
    width = ((6**n * factorial(n)).bit_length()+9)//8
    B = 1 << (8*width)
    bias = [0]
    for _ in range(rank+1):
        bias.append(bias[-1]*B + B//2)
    A = [[0]*m for _ in range(n+1)]
    H = None
    for i in range(n+1):
        for f,(d,_,_) in enumerate(types):
            if not d <= i <= sizes[f]:
                continue
            p = i-d
            if i == 0:
                K = 1
            elif p == 0 or A[i][f] == 0:
                continue
            else:
                # K(C)=(-1)^nu(C) (Z T^-1)_{empty,C}. For proper-subset
                # sum A, (1-x)K = x^p A(1/x)-A(x), by H T=Z and reciprocity.
                raw = (A[i][f]+bias[p+1]).to_bytes((p+1)*width, 'little')
                v = [int.from_bytes(raw[j:j+width], 'little')-B//2
                     for j in range(0,len(raw),width)]
                assert v[-1] == 0
                sg = (-1)**p
                h, run = [], 0
                for k in range(p):
                    run += sg*(v[p-k]-v[k])
                    h.append(run)
                assert h == h[::-1] and min(h) >= 0
                if i == n:
                    H = h
                K = sg*int.from_bytes(b''.join(z.to_bytes(width,'little') for z in h), 'little')
                if not K:
                    continue
            for g,terms in edges[f]:
                rows = [(v,choose[s-i]) for s,v in terms]
                for j in range(max(1,types[g][0]-d), sizes[g]-i+1):
                    mult = sum(v*row[j] for v,row in rows)
                    assert mult >= 0
                    if mult:
                        A[i+j][g] += mult*K
    assert H is not None and H[0] == sum(w*a**l*b**r for (l,r),w in weights.items())
    rem = H[:]
    G = []
    for k in range((rank-1)//2+1):
        z = rem[k]
        G.append(z)
        for j in range(rank-2*k):
            rem[k+j] -= z*choose[rank-1-2*k][j]
    assert not any(rem) and min(G) >= 0 and G[0] > 0
    while not G[-1]:
        G.pop()
    return G

def primitive(v):
    c = reduce(zgcd, v)
    return [x//abs(c) for x in v]

def variations(s):
    s = [x for x in s if x]
    return sum((a < 0) != (b < 0) for a,b in zip(s,s[1:]))

def sturm(g):
    a = primitive(list(map(mpz,g)))
    b = primitive([i*a[i] for i in range(1,len(a))])
    inf, zero = [], []
    def record(v):
        inf.append((-1)**(len(v)-1)*v[-1])
        zero.append(v[0])
    record(a)
    while b:
        record(b)
        r = a
        while len(r) >= len(b):
            j = len(r)-len(b)
            scale = abs(b[-1])
            t = r[-1] if b[-1] > 0 else -r[-1]
            r = ([x*scale for x in r[:j]] +
                 [r[j+k]*scale-t*b[k] for k in range(len(b)-1)])
            while r and not r[-1]:
                r.pop()
        a,b = b, primitive([-x for x in r]) if r else []
    if len(a) > 1:
        import sympy as sp
        t = sp.Symbol('t')
        sq = sp.Poly.from_list(g[::-1], t, domain=sp.ZZ).sqf_part()
        return sturm([int(c) for c in reversed(sq.all_coeffs())])
    return len(g)-1, variations(inf), variations(zero)

start = monotonic()
geos = {q:geometry(q) for q in (2,3)}
cases = sorted((q**3+q**2+q+1+(q+1)*(a+b-2),q,a,b)
               for q in geos for a in range(1,28) for b in range(a,28)
               if q**3+q**2+q+1+(q+1)*(a+b-2) <= 90)
print("cases", Counter(q for n,q,a,b in cases), "Sturm backend", mpz.__module__, flush=True)
counts, ratios = Counter(), {}
for case_no,(n,q,a,b) in enumerate(cases,1):
    g = gamma(q,a,b,geos[q])
    d = len(g)-1
    ds, vi, v0 = sturm(g)
    counts[q,d,ds,vi,v0] += 1
    if a == b == 1:
        print("baseline", (q,a,b), "gamma ascending", g, "certificate", (ds,vi,v0), flush=True)
    if vi-v0 != ds:
        print("DEFICIT", (q,a,b), "n", n, "gamma ascending", g,
              "degree, square-free degree, variations", (d,ds,vi,v0), flush=True)
        break
    ratios[q,a,b] = min((Fraction(g[k]**2*k*(d-k),
                                  g[k-1]*g[k+1]*(k+1)*(d-k+1)),k) for k in range(1,d))
    if case_no % 30 == 0:
        print("completed", case_no, "through", (n,q,a,b), "seconds", round(monotonic()-start,1), flush=True)
else:
    print("ALL TESTED", len(cases), "seconds", round(monotonic()-start,1))
print("certificate histogram (q, degree, square-free degree, V(-inf), V(0)): count")
print(sorted(counts.items()))
for q in geos:
    group = {k:v for k,v in ratios.items() if k[0] == q}
    if not group:
        continue
    key = min(group, key=group.get)
    val,k = group[key]
    trend = Counter()
    for (qq,a,b),(z,_) in group.items():
        if (q,a+1,b-1) in group:
            y = group[q,a+1,b-1][0]
            trend[(y>z)-(y<z)] += 1
    print("q", q, "minimum normalized Newton ratio at", key, "index", k,
          "exact floor(10^8 ratio)", (10**8*val.numerator)//val.denominator,
          "change toward balance at fixed n (-1,0,+1)", sorted(trend.items()))
```
