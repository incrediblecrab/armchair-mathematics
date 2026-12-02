```python
from itertools import product, combinations
from functools import cache
from fractions import Fraction
from math import comb, prod
import numpy as np

# Bit i represents the point (i%3, (i//3)%3, i//9) of AG(3,3).
P = np.array([(i % 3, i // 3 % 3, i // 9) for i in range(27)], dtype=np.int16)
enc = np.array([1, 3, 9], dtype=np.int16)
u, v, w = np.indices((26, 26, 26), dtype=np.int16).reshape(3, -1) + 1
ok = (np.cross(P[u], P[v]) * P[w]).sum(axis=1) % 3 != 0
mat = np.stack((P[u[ok]], P[v[ok]], P[w[ok]]), axis=1)
assert len(mat) == 11232
images = ((P @ mat) % 3) @ enc
bits = np.left_shift(np.uint32(1), images.astype(np.uint32)).T
tables = []
for off in range(0, 27, 7):
    nbits = min(7, 27-off)
    tab = np.zeros((1 << nbits, len(mat)), dtype=np.uint32)
    for i in range(1, len(tab)):
        b = i & -i
        tab[i] = tab[i-b] | bits[off+b.bit_length()-1]
    tables.append(tab)
shift = [[1 << int(i) for i in ((P-a) % 3) @ enc] for a in P]

def members(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s -= b

def gl_images(s):
    return (tables[0][s & 127] | tables[1][s >> 7 & 127] |
            tables[2][s >> 14 & 127] | tables[3][s >> 21])

# Mark exactly the affine orbit images containing the origin.
# Each affine stabilizer element has a unique preimage of the origin.
seen = np.zeros(1 << 26, dtype=np.bool_)
levels = [[0], [1]]
allpts = (1 << 27)-1
for k in range(2, 14):
    level = []
    mass = 0
    for parent in levels[-1]:
        for i in members(allpts ^ parent):
            s = parent | (1 << i)
            if seen[s >> 1]:
                continue
            level.append(s)
            ix = list(members(s))
            stab = 0
            for a in ix:
                vals = gl_images(sum(shift[a][j] for j in ix))
                seen[vals >> 1] = True
                stab += int(np.count_nonzero(vals == s))
            assert 303264 % stab == 0
            mass += 303264 // stab
    assert mass == comb(27, k), (k, mass)
    levels.append(level)
reps = [s for layer in levels for s in layer]
reps += [allpts ^ s for s in reps]
print("AGL orbit counts, sizes 0..13:", list(map(len, levels)),
      "total including complements:", len(reps), flush=True)

dirs = [d for d in P[1:] if next(int(c) for c in d if c) == 1]
lines = sorted({sum(1 << int(((p+t*d) % 3) @ enc) for t in range(3))
                for d in dirs for p in P})
planes = [sum(1 << i for i in range(27) if int(P[i] @ d) % 3 == c)
          for d in dirs for c in range(3)]
inplane = [[i for i,l in enumerate(lines) if l & h == l] for h in planes]
assert len(lines) == 117 and len(planes) == 39

def signature(s):
    # Entry m counts affine flags whose vector ranks are the bits of m.
    f = [0]*16
    f[0], f[1] = 1, s.bit_count()
    occ = [(s & l).bit_count() for l in lines]
    for h in occ:
        if h >= 2:
            f[2] += 1
            f[3] += h
    for p, ids in zip(planes, inplane):
        counts = [occ[i] for i in ids if occ[i] >= 2]
        if len(counts) >= 2:
            f[4] += 1
            f[5] += (p & s).bit_count()
            f[6] += len(counts)
            f[7] += sum(counts)
    if not any((s & h) == s for h in planes):
        f[8:] = f[:8]
    return tuple(f)

sigrep = {signature(s): s for s in reps}
print("distinct prefix flag vectors:", len(sigrep), flush=True)

@cache
def gb(q,n,k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gb(q,n-1,k-1) + q**k * gb(q,n-1,k)

def gamma_map(q,r):
    n = r-1
    dim = n//2+1
    # Return the constant term (baseline) and 15 linear prefix corrections.
    cols = [[0]*16 for _ in range(dim)]
    for J in range(1 << n):
        ranks = [j+1 for j in members(J)]
        chain = ranks + [r]
        suff = [1]*len(chain)
        for i in range(len(ranks)-1,-1,-1):
            j,k = chain[i:i+2]
            suff[i] = gb(q,r-j,k-j)*suff[i+1]
        a = chain[0]
        base = (gb(q,r,a)-gb(q,3,a))*suff[0]
        terms = [(0,base)]
        pref = 0
        for i,j in enumerate(ranks):
            if j > 4:
                break
            pref |= 1 << (j-1)
            k = chain[i+1]
            terms.append((pref,(gb(q,r-j,k-j)-gb(q,4-j,k-j))*suff[i+1]))
        for S in range(1 << (n-1)):
            if (S & (S << 1)) or (S & J):
                continue
            d = S.bit_count()
            sign = (-1)**(n-d-J.bit_count())
            for m,val in terms:
                cols[d][m] += sign*val
    return cols

def puregamma(cols, f, full, N):
    return tuple(row[0]+N*sum(row[i]*(f[i]-full[i]) for i in range(1,16))
                 for row in cols)

def val(g,a,b):
    return sum(c*(-a)**i*b**(len(g)-1-i) for i,c in enumerate(g))

def discr(g):
    if len(g) == 3:
        a,b,c = g
        return b*b-4*a*c
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*d*b**3-27*a*a*d*d+18*a*b*c*d

full = signature(allpts)
for r in (6,7):
    N = 2**(r-4)
    cols = gamma_map(3,r)
    G = {pureg amma: s for f,s in [] for pureg amma in []} if False else {}
    for f,s in sigrep.items():
        G[puregamma(cols,f,full,N)] = s
    assert all(min(g) > 0 for g in G)
    print("rank",r,"distinct pure gammas",len(G),"full",tuple(row[0] for row in cols),
          "min pure discriminant",min(map(discr,G)), flush=True)
    for g,s in G.items():
        if discr(g) < 0:
            print("NEGATIVE PURE",r,s,g,discr(g))
            break
    rats = sorted({Fraction(a,b) for a in range(1,41) for b in range(1,31)},
                  key=lambda z:(z.numerator+z.denominator,z.denominator))
    neg = pos = None
    for z in rats:
        hi = max(val(g,z.numerator,z.denominator) for g in G)
        if hi < 0:
            neg = z
            print("all pure: max scaled Gamma(-%s) =" % z,hi)
            break
    if r == 7 and neg is not None:
        for z in rats:
            if z <= neg:
                continue
            lo = min(val(g,z.numerator,z.denominator) for g in G)
            if lo > 0:
                pos = z
                print("all pure: min scaled Gamma(-%s) =" % z,lo)
                break
    if r == 6:
        top,bot = 0,1
        def check(g,s,t,h):
            global top,bot,record
            a,b,c = g
            num,den = 4*a*c,b*b
            if num*bot > top*den:
                top,bot,record = num,den,(s,t,h,g)
        for g,s in G.items():
            check(g,s,s,N)
        for (g,s),(k,t) in combinations(G.items(),2):
            for h in range(1,N):
                mix = tuple((h*x+(N-h)*y)//N for x,y in zip(g,k))
                check(mix,s,t,h)
        print("max R, pure/two-pattern integer mixtures:",Fraction(top,bot),
              "masks S,T, #S, gamma:",record, flush=True)
    elif neg is None or pos is None:
        for (g,s),(k,t) in combinations(G.items(),2):
            for h in range(1,N):
                mix = tuple((h*x+(N-h)*y)//N for x,y in zip(g,k))
                if discr(mix) < 0:
                    print("NEGATIVE MIX",r,s,t,h,mix,discr(mix))
                    raise SystemExit
        print("no negative two-pattern discriminant")
```
