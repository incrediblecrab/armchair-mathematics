```python
from collections import defaultdict, Counter
from functools import lru_cache
from itertools import product

# Exhaust all cut sizes on the same core. Compress a two-terminal piece to:
# (cut-label XOR at its poles, shortest even/odd pole distances capped at 15,
#  attainable pole differences for homomorphisms to C13).
# Pack the histogram of cut sizes as a polynomial evaluated at 2^96.
# There are at most 2^41 * 12^8 * 8^2 chain-count vectors, so no digit carries.
B = 96
DIG = (1 << B) - 1
INF = 15
ALL = (1 << 13) - 1

def digit(p,k):
    return (p >> (k*B)) & DIG

def rot(a,t):
    t %= 13
    return ((a << t) | (a >> (13-t))) & ALL

@lru_cache(None)
def plus(a,b):
    if not a or not b: return 0
    if a==ALL or b==ALL: return ALL
    z = 0
    while a:
        i = a & -a
        a ^= i
        z |= rot(b,i.bit_length()-1)
    return z

@lru_cache(None)
def steps(h):
    return sum(1 << d for d in {i % 13 for i in range(-h,h+1,2)})

def path(L):
    out = defaultdict(int)
    for x in range(L+1):
        h = L+x
        d = [INF,INF]
        d[h%2] = min(INF,h)
        out[x%2,*d,steps(h)] += 1 << (x*B)
    return dict(out)

def series(A,C):
    out = defaultdict(int)
    for (p,e,o,m),v in A.items():
        for (q,f,t,n),w in C.items():
            sig = (p^q,min(INF,e+f,o+t),min(INF,e+t,o+f),plus(m,n))
            out[sig] += v*w
    return dict(out)

@lru_cache(None)
def diamond_mask(h1,h2,h3,h4,m):
    # Poles l,r; four arms l-a,a-r,l-b,b-r; central gadget a-b.
    z = 0
    for t in range(13):
        aa = steps(h1) & rot(steps(h2),t)
        bb = steps(h3) & rot(steps(h4),t)
        if bb & plus(aa,m): z |= 1<<t
    return z

def diamond(central):
    out = defaultdict(int)
    for p,a,b in product(range(2),repeat=3):
        # Fix the cut-side label at the left pole to 0.
        hs = (1+a,1+(p^a),1+b,1+(p^b))
        h1,h2,h3,h4 = hs
        for (q,e,o,m),v in central.items():
            if q != a^b: continue
            ds = (e,o)
            # The outside four-arm cycle is even. Each other new simple
            # cycle uses a central pole path and passes through l or r.
            if any(h+ds[1^(h%2)]<15 for h in (h1+h3,h2+h4)): continue
            d = [INF,INF]
            for h in (h1+h2,h3+h4):
                d[h%2] = min(d[h%2],h)
            for h in (h1+h4,h2+h3):
                for i,t in enumerate(ds):
                    j = (h%2)^i
                    d[j] = min(d[j],h+t)
            mask = diamond_mask(*hs,m)
            out[p,*d,mask] += v << (B*(sum(hs)-4))
    return dict(out)

# Base = a triangle on poles 0,2,14. On each of 0--2 and 0--14
# sits a four-arm diamond with central path-of-gadgets (7,D,D).
# On 2--14 is (D,D,1,D,D), where D is a unit-arm diamond
# with an eleven-edge central path. Each internal vertex is private.
D = diamond(path(11))
DD = series(D,D)
cap = diamond(series(path(7),DD))
link = series(series(DD,path(1)),DD)
print("signature counts: small diamond, diamond pair, cap, link:",
      len(D),len(DD),len(cap),len(link),flush=True)

# Join the two caps in series, then close in parallel with the link.
# An odd cycle that is not internal to a piece must traverse both parallel
# pieces. This is the parity-double-cover distance test after pole elimination.
CC = series(cap,cap)
legal = good = bad = 0
fails = Counter()
for (p,e,o,m),v in CC.items():
    for (q,f,t,n),w in link.items():
        if p!=q or min(e+t,o+f)<15: continue
        count = v*w
        legal += count
        if m & n:
            good += count
        else:
            bad += count
            fails[(e,o,f,t,m,n)] += 1
assert legal==good+bad
rows = [(k,digit(legal,k),digit(good,k),digit(bad,k)) for k in range(144)
        if digit(legal,k)]
assert rows and rows[0][0:2]==(22,6458)
print("cut size, legal chain-count vectors, certified by C13, unresolved:")
print("first sizes:",rows[:12],"last size:",rows[-1])
print("all sizes totals:",tuple(sum(row[j] for row in rows) for j in (1,2,3)),
      "sizes covered:",len(rows))
print("unresolved by size:",[(k,b) for k,_,_,b in rows if b])
print("unresolved signature pairs:",len(fails),sorted(fails.items())[:12])
```
