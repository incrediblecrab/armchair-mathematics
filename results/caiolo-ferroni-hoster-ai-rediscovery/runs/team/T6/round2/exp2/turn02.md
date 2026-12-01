```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb

def bits(x):
    while x:
        b = x & -x
        yield b
        x ^= b

def gamma(p, D):
    g = []
    for i in range(D//2 + 1):
        g.append(p[i] - sum(v*comb(D-2*j, i-j) for j,v in enumerate(g)))
    assert list(p) == [sum(v*comb(D-2*j, i-j) for j,v in enumerate(g)
                           if j <= i <= D-j) for i in range(D+1)]
    return tuple(g)

fano = []
for z in range(128):
    span = {0}
    for b in bits(z):
        span |= {w ^ b.bit_length() for w in span}
    fano.append((len(span).bit_length()-1, sum(1 << (w-1) for w in span if w)))

def test(r, m, k):
    d = r-1
    E = (1 << (7+m+k))-1
    U = (1 << m)-1
    rk, cl, need = [], [], []
    for z in range(E+1):
        f, fc = fano[z & 127]
        u = (z >> 7) & U
        free = z >> (7+m)
        j = f + min(2, u.bit_count()) + free.bit_count()
        rk.append(j)
        cl.append(fc | ((U if u.bit_count() >= 2 else u) << 7) | (free << (7+m)))
        v = cl[z] if j < d else z
        if j >= d:
            for b in bits(z):
                v |= need[z^b]
        need.append(v)

    low = sorted((z for z in range(E) if rk[z] < d and cl[z] == z), key=rk.__getitem__)
    blocks = [z for z in range(E) if rk[z] >= d and need[z] == z]
    assert blocks == [z for z in range(E) if rk[z] >= d and cl[z] == z]
    rows = [z for z in blocks if rk[z] == d]
    big = [z for z in blocks if rk[z] > d]
    bases = [z for z in range(E) if z.bit_count() == rk[z] == d]
    assert {cl[B] for B in bases} == set(rows)
    assert all((B & h == B) == (cl[B] & h == cl[B]) for B in bases for h in blocks)
    allrows = (1 << len(rows))-1
    cover = [sum(1 << i for i,z in enumerate(rows) if z & h == z) for h in big]
    assert all(v.bit_count() > 1 for v in cover)

    P = {0:(1,)}
    def augment(h, j):
        p = [0]*(j+1)
        for z in low:
            if z == h or z & h != z:
                continue
            gap = j-rk[z]
            sign = 1 if gap % 2 else -1
            for i,v in enumerate(P[z]):
                for e in range(gap+1):
                    p[i+e] += sign*v
        assert p == p[::-1]
        return tuple(p)
    for h in low[1:]:
        P[h] = augment(h,rk[h])
    A = {h:gamma(augment(h,d),d) for h in blocks+[E]}
    G = tuple(sum(A[h][i] for h in rows)-A[E][i] for i in range(3))
    change = [tuple(A[h][i]-sum(A[rows[b.bit_length()-1]][i] for b in bits(v))
                    for i in range(3)) for h,v in zip(big,cover)]

    # Each packing of optional blocks has exactly one completion by singleton rows.
    # Enumerate labeled packings; no LP and no symmetry assumptions.
    compat = [sum(1 << j for j in range(i+1,len(big)) if not v & cover[j])
              for i,v in enumerate(cover)]
    counts, witness = Counter(), {}
    def visit(avail, a,b,c, chosen):
        g = (a,b,c)
        counts[g] += 1
        witness.setdefault(g,chosen)
        while avail:
            bit = avail & -avail
            avail ^= bit
            i = bit.bit_length()-1
            x,y,z = change[i]
            visit(avail & compat[i], a+x,b+y,c+z, chosen | bit)
    visit((1 << len(big))-1,*G,0)

    def hyperplanes(g):
        used, hs = 0, []
        for bit in bits(witness[g]):
            i = bit.bit_length()-1
            assert not used & cover[i]
            used |= cover[i]
            hs.append(big[i])
        hs += [rows[b.bit_length()-1] for b in bits(allrows ^ used)]
        assert all(sum(B & h == B for h in hs) == 1 for B in bases)
        return hs

    def independently_check(g):
        hs = hyperplanes(g)
        # Recompute H* directly from Theorem 4.1, grouping by penultimate flat.
        flats = low + hs + [E]
        ranks = [rk[z] for z in low] + [d]*len(hs) + [r]
        H, mu = [], []
        for i,h in enumerate(flats):
            contained = [j for j in range(i) if flats[j] & h == flats[j]]
            col = {i:1}
            for j in reversed(contained):
                col[j] = -sum(v for l,v in col.items() if flats[j] & flats[l] == flats[j])
            mu.append(col)
            p = [0]*max(1,ranks[i])
            p[0] = (-1)**ranks[i]*col[0]
            for j in contained:
                gap = ranks[i]-ranks[j]
                v = (-1)**gap*col[j]
                for e in range(1,gap):
                    for l,u in enumerate(H[j]):
                        p[e+l] += v*u
            H.append(p)
        assert gamma(H[-1],d) == g
        return H[-1], hs

    assert all(a > 0 and b >= 0 and c >= 0 for a,b,c in counts)
    quadratic = [g for g in counts if g[2] > 0]
    disc = lambda g: g[1]**2 - 4*g[0]*g[2]
    neg = [g for g in quadratic if disc(g)<0]
    print("seed", (r,m,k), "bases/rows/optional", (len(bases),len(rows),len(big)),
          "labeled covers", sum(counts.values()), "distinct Gamma", len(counts),
          "canonical", G, "degree drops", sum(counts[g] for g in counts if not g[2]), flush=True)
    if neg:
        g = neg[0]
        p, hs = independently_check(g)
        print("HIT Gamma",g,"H* ascending",p,"Delta",disc(g),"hyperplane masks",sorted(hs),flush=True)
        return
    assert all(g[1] > 0 for g in quadratic)
    ratio = lambda g: Fraction(4*g[0]*g[2],g[1]**2)
    best = max(quadratic,key=ratio)
    p,_ = independently_check(best)
    if best != G:
        independently_check(G)
    rem = quadratic[:]
    cuts = []
    while rem:
        a,b,c = G if not cuts else rem[0]
        s = Fraction(-b,2*c)
        def value(g):
            return g[0]+s*(g[1]+s*g[2])
        upper = max(map(value,rem))
        rem = [g for g in rem if value(g)>0]
        cuts.append((str(s),str(upper),sum(counts[g] for g in rem)))
    print("best 4ac/b^2",str(ratio(best)),"Gamma",best,"H* ascending",p,
          "Delta",disc(best),"attaining covers",sum(counts[g] for g in quadratic if ratio(g)==ratio(best)),
          "min Delta",min(map(disc,quadratic)),"max 16Gamma(-1/4)",max(16*a-4*b+c for a,b,c in counts),
          "cuts(s,max,surviving covers)",cuts,flush=True)

for args in product((5,6),(3,4),(1,2)):
    test(*args)
```
