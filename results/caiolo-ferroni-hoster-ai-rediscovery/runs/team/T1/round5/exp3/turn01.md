```python
from collections import Counter
from itertools import accumulate, permutations, product
from math import comb
import sympy as sp

z = sp.Symbol("z")
orders = ["".join(p) for p in permutations("ALC")]

def cube_type(mask):
    span = {0}
    for v in range(8):
        if mask >> v & 1:
            span |= {w ^ (8 | v) for w in span}
    return mask.bit_count(), len(span).bit_length() - 1

types = [cube_type(s) for s in range(256)]
orbit = Counter(types)
below, adds = {}, {}
for s, a in enumerate(types):
    inc = Counter(types[t] for t in range(256) if t & s == t)
    ext = {types[s | (1 << v)] for v in range(8) if not (s >> v & 1)}
    assert below.setdefault(a, inc) == inc and adds.setdefault(a, ext) == ext
assert len(orbit) == 10 and orbit[4, 3] == 14 and orbit[4, 4] == 56

def compute(k, m, order):
    R, n = k + 5, 8 + k + m
    ix = tuple("ALC".index(ch) for ch in order)
    i, j, h = ix
    caps = (4, 2, k - 1)
    choose = [[comb(b, a) for a in range(b + 1)] for b in range(max(k, m) + 1)]
    ranks = {}
    for a, l, c in product(orbit, range(m + 1), range(k + 1)):
        sizes = (a[0], l, c)
        rs = (a[1], min(l, 2), min(c, k - 1))
        v, cap = rs[i], caps[i]
        for t in (j, h):
            v += rs[t] + min(cap - v, sizes[t] - rs[t])
            cap += caps[t]
        assert v == min(rs[i] + sizes[j] + sizes[h],
                        caps[i] + rs[j] + sizes[h], caps[i] + caps[j] + rs[h])
        ranks[a, l, c] = v

    flats = [(r, a, l, c) for (a, l, c), r in ranks.items()
             if (l == m or ranks[a, l + 1, c] > r)
             and (c == k or ranks[a, l, c + 1] > r)
             and all(ranks[b, l, c] > r for b in adds[a])]
    bottom, top = ((0, 0), 0, 0), ((8, 4), m, k)
    assert ranks[top] == R and len([1 for r, *_ in flats if r == R]) == 1
    F = {bottom: [1]}
    # One packed digit per rank set for the independent flag computation.
    # A fixed-rank-set flag count is at most the number of maximal chains, <= n**R.
    width = R * n.bit_length() // 8 + 1
    bits = 8 * width
    flag = {bottom: 1}
    for r, a, l, c in sorted(flats):
        key = a, l, c
        if key == bottom:
            continue
        sums = [[0] * (u + 1) for u in range(r)]
        words = [0] * r
        for b, cube_mult in below[a].items():
            for ll, line_mult in enumerate(choose[l]):
                mult = cube_mult * line_mult
                for cc, circ_mult in enumerate(choose[c]):
                    low = b, ll, cc
                    f = F.get(low)
                    if f is None:
                        continue
                    u = len(f) - 1
                    w = mult * circ_mult
                    dest = sums[u]
                    for t, val in enumerate(f):
                        dest[t] += w * val
                    if u:
                        words[u] += w * flag[low]

        # Prop. 4.6: multiply each rank sum by a signed string of ones.
        diff = [0] * (r + 2)
        for u, row in enumerate(sums):
            gap = r - u
            sign = 1 if gap % 2 else -1
            for t, val in enumerate(row):
                diff[t] += sign * val
                diff[t + gap + 1] -= sign * val
        F[key] = list(accumulate(diff[:-1]))
        assert F[key] == F[key][::-1]
        flag[key] = 1 + sum(words[u] << (bits * (1 << (u - 1))) for u in range(1, r))
        if key == top:
            H = F[key][:]
            for u, row in enumerate(sums):
                gap = R - u
                for t, val in enumerate(row):
                    H[t + gap] += (-1)**gap * val
            assert H.pop() == 0 and H == H[::-1]

    mu = sum((-1)**(a[0]+l+c) * orbit[a] * choose[m][l] * choose[k][c]
             for (a, l, c), r in ranks.items() if r == R)
    assert H[0] == (-1)**R * mu > 0
    D = R - 1
    rem, gamma = H[:], []
    for t in range(D // 2 + 1):
        g = rem[t]
        gamma.append(g)
        for b in range(D - 2*t + 1):
            rem[t+b] -= g * comb(D - 2*t, b)
    assert not any(rem)

    # Theorem 4.9: count flags by their last proper flat, then invert flag f to h.
    N = 1 << D
    raw = flag[top].to_bytes(N * width, "little")
    beta = [int.from_bytes(raw[i:i+width], "little") for i in range(0, len(raw), width)]
    for j in range(D):
        bit = 1 << j
        for start in range(bit, N, 2 * bit):
            for t in range(start, start + bit):
                beta[t] -= beta[t - bit]
    check = [0] * len(gamma)
    for S in range(N // 2):
        if not (S & (S << 1)):
            check[S.bit_count()] += beta[(N-1) ^ S]
    assert check == gamma and min(beta) >= 0
    return H, gamma, len(flats)

def sturm(P):
    S = P.sqf_part()
    seq = [S, S.diff()]
    while True:
        rem = -seq[-2].to_field().rem(seq[-1].to_field())
        if rem.is_zero:
            break
        seq.append(rem.clear_denoms(convert=True)[1].primitive()[1])
    signs = []
    for endpoint in (-1, 0, 1):
        row = [int(sp.sign(p.TC() if endpoint == 0 else
                           p.LC() * endpoint**p.degree())) for p in seq]
        signs.append(row)
    def variations(row):
        row = [s for s in row if s]
        return sum(a != b for a, b in zip(row, row[1:]))
    return S.degree(), tuple(map(variations, signs)), signs

def interlacer(group):
    intervals = [x["I"] for x in group]
    d = len(intervals[0])
    cuts = []
    for j in range(d - 1):
        lo = max(I[j][1] for I in intervals)
        hi = min(I[j+1][0] for I in intervals)
        if lo >= hi:
            if max(I[j][0] for I in intervals) > min(I[j+1][1] for I in intervals):
                return ("NO", j+1)
            return ("needs refinement", j+1)
        options = [-sp.Integer(2)**e for e in range(-80, 81) if lo < -sp.Integer(2)**e < hi]
        if options:
            cut = min(options, key=lambda x: abs(x-(lo+hi)/2))
        else:
            den = 1
            while sp.floor(lo*den) + 1 >= hi*den:
                den *= 2
            cut = (sp.floor(lo*den) + 1) / den
        assert all(sp.sign(x["P"].eval(cut)) == (-1)**(d-j-1) for x in group)
        cuts.append(cut)
    return tuple(cuts)

results = {}
for k in (6, 10):
    ms = (k-2, k+2, 2*k)
    for m in ms:
        group = []
        for o in orders:
            H, g, nf = compute(k, m, o)
            P = sp.Poly.from_list(g[::-1], z, domain=sp.ZZ)
            sd, V, signs = sturm(P)
            if V[0]-V[1] < sd:
                print("DEFICIT", k, m, o, "H ascending", H, "gamma", g,
                      "sqf degree", sd, "Sturm signs", signs, "variations", V, flush=True)
            I = [ab for ab, multiplicity in P.intervals(eps=sp.Rational(1, 2**42))
                 for _ in range(multiplicity)]
            rec = dict(P=P, I=I, H=H, g=g, nf=nf, sv=(sd,V), order=o)
            results[k,m,o] = rec
            group.append(rec)
        print("k,m", k, m, "distinct", len(set(x["P"] for x in group)),
              "squarefree degrees / Sturm", dict(Counter(x["sv"] for x in group)),
              "flat orbit counts", [x["nf"] for x in group], flush=True)
        if all(len(x["I"]) == x["P"].degree() for x in group):
            print("common cuts (sorted)", interlacer(group))
            patterns = Counter()
            for j in range(len(group[0]["I"])):
                byroot = sorted(group, key=lambda x: x["I"][j][0])
                if all(a["I"][j][1] < b["I"][j][0] for a,b in zip(byroot,byroot[1:])):
                    patterns["<".join(x["order"] for x in byroot)] += 1
                else:
                    patterns["not strictly resolved"] += 1
            print("order patterns across root indices", dict(patterns), flush=True)
    family = [results[k,m,o] for m in ms for o in orders]
    if all(len(x["I"]) == x["P"].degree() for x in family):
        print("all 18, k =", k, "common cuts", interlacer(family))
        directions = Counter()
        for o in orders:
            for a,b in zip(ms, ms[1:]):
                I, J = results[k,a,o]["I"], results[k,b,o]["I"]
                directions["toward zero" if all(i[1]<j[0] for i,j in zip(I,J)) else
                           "away from zero" if all(j[1]<i[0] for i,j in zip(I,J)) else "mixed/unresolved"] += 1
        print("increasing m, counts of whole-polynomial shifts", dict(directions))
    for m,o in ((ms[0],"ALC"), (ms[-1],"CLA")):
        print("sample gamma ascending", k, m, o, results[k,m,o]["g"], flush=True)
print("completed", len(results), "exact recursions, flag checks, and Sturm tests")
```
