```python
from itertools import combinations
from functools import cache
from fractions import Fraction
from math import comb
import numpy as np

def members(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s -= b

P = np.array([(i % 3, i // 3 % 3, i // 9) for i in range(27)], dtype=np.int16)
enc = np.array([1, 3, 9], dtype=np.int16)
u,v,w = np.indices((26,26,26), dtype=np.int16).reshape(3,-1) + 1
ok = (np.cross(P[u],P[v])*P[w]).sum(axis=1) % 3 != 0
mat = np.stack((P[u[ok]], P[v[ok]], P[w[ok]]), axis=1)
assert len(mat) == 11232
images = ((P @ mat) % 3) @ enc
bits = np.left_shift(np.uint32(1), images.astype(np.uint32)).T
tables = []
for off in range(0,27,7):
    tab = np.zeros((1 << min(7,27-off), len(mat)), dtype=np.uint32)
    for i in range(1,len(tab)):
        b = i & -i
        tab[i] = tab[i-b] | bits[off+b.bit_length()-1]
    tables.append(tab)
shift = [[1 << int(i) for i in ((P-a) % 3) @ enc] for a in P]

def gl_images(s):
    return (tables[0][s & 127] | tables[1][s >> 7 & 127] |
            tables[2][s >> 14 & 127] | tables[3][s >> 21])

seen = np.zeros(1 << 26, dtype=np.bool_)
levels = [[0],[1]]
allpts = (1 << 27)-1
for k in range(2,14):
    level, mass = [], 0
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
            assert stab and 303264 % stab == 0
            mass += 303264 // stab
    assert mass == comb(27,k), (k,mass)
    levels.append(level)
reps = [s for layer in levels for s in layer]
reps += [allpts ^ s for s in reps]
print("AGL orbit counts by size 0..13:", list(map(len,levels)),
      "total including complements:",len(reps),flush=True)

dirs = [d for d in P[1:] if next(int(c) for c in d if c) == 1]
lines = sorted({sum(1 << int(((p+t*d) % 3) @ enc) for t in range(3))
                for d in dirs for p in P})
planes = [sum(1 << i for i in range(27) if int(P[i] @ d) % 3 == c)
          for d in dirs for c in range(3)]
inplane = [[i for i,l in enumerate(lines) if l & h == l] for h in planes]
assert (len(lines),len(planes)) == (117,39)

def signature(s):
    f = [0]*16
    f[0], f[1] = 1, s.bit_count()
    occ = [(s & l).bit_count() for l in lines]
    for h in occ:
        if h >= 2:
            f[2] += 1
            f[3] += h
    for p,ids in zip(planes,inplane):
        counts = [occ[i] for i in ids if occ[i] >= 2]
        if len(counts) >= 2:
            f[4] += 1
            f[5] += (p & s).bit_count()
            f[6] += len(counts)
            f[7] += sum(counts)
    if not any((s & h) == s for h in planes):
        f[8:] = f[:8]
    return tuple(f)

sigrep = {signature(s):s for s in reps}
full = signature(allpts)
print("distinct prefix flag vectors:",len(sigrep),flush=True)

@cache
def gb(q,n,k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gb(q,n-1,k-1) + q**k*gb(q,n-1,k)

def gamma_map(q,r):
    n = r-1
    cols = [[0]*16 for _ in range(n//2+1)]
    for J in range(1 << n):
        ranks = [j+1 for j in members(J)]
        chain = ranks + [r]
        suff = [1]*len(chain)
        for i in range(len(ranks)-1,-1,-1):
            j,k = chain[i:i+2]
            suff[i] = gb(q,r-j,k-j)*suff[i+1]
        a = chain[0]
        terms = [(0,(gb(q,r,a)-gb(q,3,a))*suff[0])]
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

def puregamma(cols,f,full,N):
    return tuple(row[0]+N*sum(row[i]*(f[i]-full[i]) for i in range(1,16))
                 for row in cols)

def val(g,z):
    a,b = z.numerator,z.denominator
    return sum(c*(-a)**i*b**(len(g)-1-i) for i,c in enumerate(g))

def disc(g):
    if len(g) == 3:
        a,b,c = g
        return b*b-4*a*c
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*d*b**3-27*a*a*d*d+18*a*b*c*d

def max_two(G,N):
    num,den = 0,1
    record = None
    def check(a,b,c,s,t,h):
        nonlocal num,den,record
        p,d = 4*a*c,b*b
        if p*den > num*d:
            num,den,record = p,d,(s,t,h,(a//N,b//N,c//N))
    for (a,b,c),s in G.items():
        check(N*a,N*b,N*c,s,s,N)
    for ((a,b,c),s),((d,e,f),t) in combinations(G.items(),2):
        for h in range(1,N):
            j = N-h
            check(h*a+j*d,h*b+j*e,h*c+j*f,s,t,h)
    return Fraction(num,den),record

rats = sorted({Fraction(a,b) for a in range(1,41) for b in range(1,31)},
              key=lambda z:(z.numerator+z.denominator,z.denominator))
for r in (6,7):
    N = 2**(r-4)
    cols = gamma_map(3,r)
    G = {puregamma(cols,f,full,N):s for f,s in sigrep.items()}
    assert all(min(g) > 0 for g in G)
    worst = min(G,key=disc)
    print("rank",r,"distinct gammas",len(G),"min pure discriminant",
          disc(worst),"mask",G[worst],"gamma",worst,flush=True)
    for name,s in (("empty",0),("line",lines[0]),("plane",planes[0]),("full",allpts)):
        print(name,puregamma(cols,signature(s),full,N))
    signs = {}
    def bounds(z):
        if z not in signs:
            values = [val(g,z) for g in G]
            signs[z] = min(values),max(values)
        return signs[z]
    cert = None
    for z in rats:
        if bounds(z)[1] >= 0:
            continue
        if r == 6:
            cert = (z,bounds(z))
            break
        y = next((y for y in rats if y > z and bounds(y)[0] > 0),None)
        if y is not None:
            cert = (z,bounds(z),y,bounds(y))
            break
    print("common separators: (magnitude, scaled min/max)",cert,flush=True)
    if r == 6:
        print("max two-pattern R; masks S,T, #S, gamma:",max_two(G,N),flush=True)
    elif cert is None:
        for (g,s),(k,t) in combinations(G.items(),2):
            for h in range(1,N):
                mix = tuple((h*x+(N-h)*y)//N for x,y in zip(g,k))
                if disc(mix) < 0:
                    print("NEGATIVE MIX",r,s,t,h,mix,disc(mix))
                    raise SystemExit
        print("no negative two-pattern discriminant")
```
