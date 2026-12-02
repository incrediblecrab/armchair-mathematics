```python
from math import comb, gcd
from collections import Counter
from itertools import product

def subtract_Q(h, v, gap, count):
    scale = (-1 if gap % 2 == 0 else 1) * count
    for j, c in enumerate(v):
        t = scale * c
        for i in range(j, j + gap + 1):
            h[i] += t

def gamma(h):
    d = len(h) - 1
    assert h == h[::-1]
    rem = list(h)
    g = []
    for j in range(d // 2 + 1):
        a = rem[j]
        g.append(a)
        for i in range(d - 2*j + 1):
            rem[j+i] -= a * comb(d-2*j, i)
    assert not any(rem)
    return tuple(g)

def single_line(n, k):
    # (a,b) are counts in the complement T of a dual flat.
    def rank(a, b):
        return min(a+b, 3 if b else 2)
    states = {}
    for a in range(k+1):
        for b in range(n-k+1):
            s = rank(a, b)
            if (a and rank(a-1, b) < s) or (b and rank(a, b-1) < s):
                continue
            d = a+b-s
            h = [0]*d + [(-1)**d]
            for (i,j), (e,v) in states.items():
                if i <= a and j <= b:
                    assert e < d
                    subtract_Q(h, v, d-e, comb(a,i)*comb(b,j))
            if d:
                assert h.pop() == 0 and h == h[::-1]
            states[a,b] = d, h
    return gamma(states[k,n-k][1])

def primitive(p):
    while p and not p[-1]:
        p.pop()
    if p:
        c = gcd(*p)
        if c > 1:
            p = [a//c for a in p]
    return p

def negrem(p, q):
    # Elimination scales by |lc(q)|, never reversing a Sturm sign.
    p = p[:]
    b = abs(q[-1])
    s = 1 if q[-1] > 0 else -1
    while p and len(p) >= len(q):
        shift = len(p) - len(q)
        a = s*p[-1]
        p = [b*t for t in p]
        for j,t in enumerate(q):
            p[shift+j] -= a*t
        p = primitive(p)
    return [-t for t in p]

def sturm(g):
    p = primitive(list(g))
    assert p
    chain = [p]
    if len(p) > 1:
        chain.append(primitive([j*p[j] for j in range(1,len(p))]))
        while len(chain[-1]) > 1:
            nxt = negrem(chain[-2], chain[-1])
            if not nxt:
                # Repeated roots: rebuild the sequence for the square-free part.
                import sympy as sp
                z = sp.Symbol("z")
                sf = sp.Poly.from_list(p[::-1], z, domain=sp.ZZ).sqf_part()
                return sturm(tuple(map(int, sf.all_coeffs()[::-1])))
            chain.append(nxt)
    def variations(vals):
        return sum((a > 0) != (b > 0) for a,b in zip(vals, vals[1:]))
    minus_inf = [v[-1]*(-1)**(len(v)-1) for v in chain]
    zero_left = [next(a*(-1)**i for i,a in enumerate(v) if a) for v in chain]
    return len(p)-1, variations(minus_inf), variations(zero_left)

def obstruction(n, sizes):
    # Necessary only; a profile that survives is not thereby realized.
    total = 0
    for m,s in enumerate(sizes, 1):
        total += s
        if total - comb(m,2) > n:
            return "union of largest lines"
    if sizes:
        if sum(comb(s-1,2) for s in sizes[1:]) > comb(n-sizes[0],2):
            return "pairs outside largest line"
    return None

def pg13_direct():
    # Independent labeled-flat enumeration for PG(2,3), without profile additivity.
    pts = [p for p in product(range(3), repeat=3) if next((a for a in p if a), 0)==1]
    blocks = [sum(1<<j for j,p in enumerate(pts) if sum(a*b for a,b in zip(p,u))%3==0)
              for u in pts]
    assert len(set(blocks)) == 13 and all(b.bit_count()==4 for b in blocks)
    rank = [min(3,i.bit_count()) for i in range(1<<13)]
    for b in blocks:
        t = b
        while t:
            rank[t] = min(rank[t],2)
            t = (t-1)&b
    states = {0:(0,(1,))}
    for t in range(1,1<<13):
        bits = t
        while bits and rank[t^(bits&-bits)] == rank[t]:
            bits &= bits-1
        if bits:
            continue
        d = t.bit_count()-rank[t]
        grouped = Counter()
        u = (t-1)&t
        while u:
            if u in states:
                grouped[states[u]] += 1
            u = (u-1)&t
        grouped[states[0]] += 1
        h = [0]*d + [(-1)**d]
        for (e,v),count in grouped.items():
            subtract_Q(h,v,d-e,count)
        assert h.pop() == 0
        states[t] = (d,tuple(h))
    return len(states), gamma(states[(1<<13)-1][1])

for n in range(12,17):
    base = single_line(n, 0)
    delta = {k:tuple(v-b for v,b in zip(single_line(n,k),base)) for k in range(3,n-1)}
    assert base[0] == comb(n-1,3)
    assert all(v[0] == -comb(k,3) for k,v in delta.items())
    print("n", n, "uniform Gamma", base, flush=True)
    if n in (13,16):
        m = 13 if n==13 else 20
        g = tuple(b+m*t for b,t in zip(base,delta[4]))
        print("plane control", g, "Sturm", sturm(g), flush=True)
        if n==13:
            flats, direct = pg13_direct()
            assert direct == g
            print("PG(2,3) direct check:", flats, "dual flats", flush=True)

    def profiles(k, budget, g, sizes):
        if k == 2:
            yield g, sizes
            return
        cost = comb(k,2)
        for j in range(budget//cost+1):
            yield from profiles(k-1,budget-j*cost,g,sizes+(k,)*j)
            g = tuple(a+b for a,b in zip(g,delta[k]))

    triples, excluded, survivors = Counter(), Counter(), []
    nbad = nscreen = nscreen_bad = 0
    screen_triples = Counter()
    for g,sizes in profiles(n-2,comb(n,2),base,()):
        cert = sturm(g)
        sd, vi, vz = cert
        bad = vi-vz+int(g[0]==0) != sd
        triples[cert] += 1
        why = obstruction(n,sizes)
        if why is None:
            nscreen += 1
            screen_triples[cert] += 1
        if bad:
            nbad += 1
            if why is not None:
                excluded[why] += 1
            else:
                nscreen_bad += 1
                if len(survivors)<12:
                    survivors.append((sizes,g,cert))
    dp = [1]*(comb(n,2)+1)
    for k in range(3,n-1):
        c = comb(k,2)
        for j in range(c,len(dp)):
            dp[j] += dp[j-c]
    assert dp[-1] == sum(triples.values())
    print("pair-budget profiles", dp[-1], "Sturm triples", sorted(triples.items()))
    print("deficits", nbad, "provably unrealizable deficits", dict(excluded))
    print("after necessary packing tests", nscreen, "triples", sorted(screen_triples.items()),
          "unresolved deficits", nscreen_bad, "examples", survivors, flush=True)
```
