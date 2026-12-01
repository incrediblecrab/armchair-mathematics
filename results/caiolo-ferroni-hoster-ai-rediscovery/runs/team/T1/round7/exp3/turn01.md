```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations
from math import comb
import numpy as np
import sympy as sp

N = 1 << 15
E = N - 1
masks = np.arange(N, dtype=np.int32)
parity = np.array([(-1)**m.bit_count() for m in range(N)], dtype=np.int8)
J = tuple(range(6))
rail = [(j, (j+1) % 6) for j in J]
edges = rail + [(a+6, b+6) for a,b in rail] + [(j,j+6) for j in (0,2,4)]

def graphic_rank(n, edge_list):
    comp = np.empty((n,N), dtype=np.int8)
    comp[:,0] = np.arange(n)
    rank = np.zeros(N, dtype=np.int8)
    for k,(a,b) in enumerate(edge_list):
        h = 1 << k
        old = comp[:,:h]
        ca, cb = old[a], old[b]
        rank[h:2*h] = rank[:h] + (ca != cb)
        comp[:,h:2*h] = np.where(old == cb, ca, old)
    return rank

def flats(rank):
    f = np.ones(N, dtype=bool)
    for j in range(15):
        h = 1 << j
        rb = rank.reshape(-1,2*h)
        f.reshape(-1,2*h)[:,:h] &= rb[:,:h] < rb[:,h:]
    return f

@lru_cache(None)
def proper(b):
    return masks[(masks & b) == masks][:-1]

RL = graphic_rank(12, edges)
FL = flats(RL)
assert RL[E] == 11

# P_B = (-1)^rank(B) F*_[0,B]. If S is the sum of P_A over A<B,
# Prop. 4.6 and symmetry give (1-x)P_B = x^(rank(B)+1)S(1/x)-S(x).
def signed_aug(S, r):
    return np.cumsum(S[r+1:0:-1] - S[:r+1])

PL = np.zeros((N,13), dtype=np.int64)
PL[0,0] = 1
for b in map(int, np.flatnonzero(FL)[1:]):
    r = int(RL[b])
    PL[b,:r+1] = signed_aug(PL[proper(b)].sum(axis=0), r)

def compute(Q, FQ, i):
    R = np.minimum(RL, Q+i)
    f = flats(R)
    r = int(R[E])
    assert r == 5+i and np.array_equal(f, FQ | (FL & (RL-Q < i)))
    same = f & (R == RL)
    assert np.all(FL[same])
    # On a flat where both ranks agree, the entire restriction is unchanged.
    P = np.zeros_like(PL)
    P[same] = PL[same]
    changed = np.flatnonzero(f & ~same)
    assert changed[-1] == E
    for b in map(int, changed):
        q = int(R[b])
        S = P[proper(b)].sum(axis=0)
        P[b,:q+1] = signed_aug(S, q)
    # Proposition 4.7: x H* = (-1)^r sum_B P_B.
    xH = ((-1)**r * (S + P[E])).tolist()
    assert xH[0] == 0 and not any(xH[r+1:])
    H = tuple(xH[1:r+1])
    assert H == H[::-1]
    assert H[0] == (-1)**r * int(parity[R == r].sum()) > 0
    rem = list(H)
    G = []
    for j in range((r-1)//2+1):
        a = rem[j]
        G.append(a)
        for k in range(r-2*j):
            rem[j+k] -= a*comb(r-1-2*j,k)
    assert not any(rem)
    return R, f, H, tuple(G)

def gamma_from_flags(R, f):
    r = int(R[E])
    n = 1 << (r-1)
    chains = np.zeros((N,n), dtype=np.int64)
    chains[0,0] = 1
    for b in map(int, np.flatnonzero(f)[1:-1]):
        h = 1 << (int(R[b])-1)
        chains[b,h:2*h] = chains[proper(b),:h].sum(axis=0)
    beta = chains[:-1].sum(axis=0)
    for j in range(r-1):
        h = 1 << j
        block = beta.reshape(-1,2*h)
        block[:,h:] -= block[:,:h]
    assert min(beta) >= 0
    g = [0]*((r-1)//2+1)
    for s in range(n//2):
        if not (s & (s << 1)):
            g[s.bit_count()] += int(beta[(n-1)^s])
    return tuple(g)

def inverse(p):
    return tuple(p.index(j) for j in J)

D = [tuple((a*j+b) % 6 for j in J) for a in (1,-1) for b in (0,2,4)]
def canonical(p):
    return min(tuple(d[q[inverse(d)[j]]] for j in J)
               for q in (p,inverse(p)) for d in D)

def stratum(p):
    return (sum(p[j] == j for j in (0,2,4)),
            sum((p[b]-p[a]) % 6 in (1,5) for a,b in rail))

groups = defaultdict(list)
rep = {}
for p in permutations(J):
    groups[stratum(p)].append(p)
    rep[p] = canonical(p)
assert all(stratum(p) == stratum(q) for p,q in rep.items())
pilots = {p for group in groups.values() for p in (group[0],group[-1])}
pilot_reps = {rep[p] for p in pilots}
order = sorted(pilot_reps) + sorted(set(rep.values())-pilot_reps)
print("strata, labelled pilots, pilot orbits, total orbits:",
      len(groups), len(pilots), len(pilot_reps), len(order), flush=True)

t = sp.Symbol("t")
def poly(g):
    return sp.Poly.from_list(list(g[::-1]), gens=t, domain=sp.QQ)

@lru_cache(None)
def sturm(g):
    P = poly(g)
    B = P.sqf_part()
    seq = B.sturm()
    def variations(vals):
        signs = [1 if v > 0 else -1 for v in vals if v != 0]
        return sum(a != b for a,b in zip(signs,signs[1:]))
    v = (variations([s.LC()*(-1)**s.degree() for s in seq]),
         variations([s.TC() for s in seq]),
         variations([s.LC() for s in seq]))
    return P.degree(), B.degree(), v

rows = {}
for p in order:
    image = J+p
    Q = graphic_rank(6, [(image[a],image[b]) for a,b in edges])
    assert Q[E] == 5 and np.all(Q <= RL)
    FQ = flats(Q)
    for i in (2,3,4):
        R, f, H, G = compute(Q, FQ, i)
        deg, sd, v = sturm(G)
        failure = v[0]-v[1] != sd
        if p == J or failure:
            assert gamma_from_flags(R, f) == G
            print("identity" if p == J else "FAILURE", p, "i", i,
                  "H ascending", H, "G ascending", G,
                  "sqfree degree", sd, "Sturm (-inf,0,+inf)", v, flush=True)
        rows[p,i] = G
        if failure:
            print("square-free Sturm chain:", [s.as_expr() for s in poly(G).sqf_part().sturm()])
            raise SystemExit

for i in (2,3,4):
    gs = sorted({rows[p,i] for p in order})
    stats = Counter(sturm(rows[rep[p],i]) for p in rep)
    d = len(gs[0])-1
    print("i", i, "distinct pilot/full", len({rows[p,i] for p in pilot_reps}), len(gs),
          "Sturm (degree,sqfree degree,variations): labelled counts", dict(stats))
    print("coefficient ranges:", [(min(g[j] for g in gs),max(g[j] for g in gs))
                                  for j in range(d+1)])
    per_group = {k: len({rows[rep[p],i] for p in ps}) for k,ps in groups.items()}
    key = max(per_group, key=per_group.get)
    print("max distinct G within one stratum", key, per_group[key], "out of", len(groups[key]))
    if not all(sturm(g)[0] == sturm(g)[1] == d for g in gs):
        continue
    intervals = []
    for g in gs:
        reflected = poly(tuple(a*(-1)**j for j,a in enumerate(g)))
        roots = reflected.intervals(eps=sp.Rational(1,10**6))
        assert len(roots) == d and all(m == 1 for ab,m in roots)
        intervals.append([ab for ab,m in roots])
    cuts = []
    for j in range(1,d):
        lo = max(s[j-1][1] for s in intervals)
        hi = min(s[j][0] for s in intervals)
        if lo >= hi:
            print("no certified common cut at gap", j, "bounds", lo, hi)
            break
        for den in range(1,10001):
            num = int(lo*den)+1
            if num < hi*den:
                cuts.append(sp.Rational(num,den))
                break
    if len(cuts) == d-1:
        margins = []
        for j,c in enumerate(cuts,1):
            a,b = int(c.p),int(c.q)
            margins.append(min((-1)**j * sum(v*(-a)**k*b**(d-k)
                                               for k,v in enumerate(g)) for g in gs))
        assert min(margins) > 0
        print("common cuts t, from 0 toward -infinity:", [-c for c in cuts],
              "sharp signed denominator-cleared minima:", margins, flush=True)
```
