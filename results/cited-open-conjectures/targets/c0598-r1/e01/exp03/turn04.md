```python
from itertools import combinations, product, permutations
from functools import lru_cache, cache
from collections import Counter
from time import monotonic

# Same planted family. Let the cops use previously visited robber vertices as
# well as the seven pins. Give the robber every individually P6-free extension
# of the visible core, even if different replies need incompatible extensions.
# A cop win in this stronger-robber game certifies the whole planted family.
base = (0, 1, 2, 4, 8, 17, 9)  # row j gives neighbors with index < j

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def code(B, I):
    return sum(((B[j] >> i) & 1) << k for k,(i,j) in
               enumerate((i,j) for p,j in enumerate(I) for i in I[:p]))

# Delete vertex 5 from every labeled P6. Record its forbidden attachments
# to each possible induced graph on the five remaining vertices.
bad = {}
for p in permutations(range(6)):
    if p[0] < p[-1]:
        g = [0]*6
        for a,b in zip(p,p[1:]):
            a,b = sorted((a,b))
            g[b] |= 1 << a
        bad.setdefault(code(g,range(5)),set()).add(g[5])
assert sum(map(len,bad.values())) == 360

@cache
def columns(b):
    full = (1 << (1 << b))-1
    return tuple((full // ((1 << (2 << i))-1)) * (((1 << (1 << i))-1) << (1 << i))
                 for i in range(b))

@cache
def groups(b, I):
    L = [(1 << (1 << b))-1]
    for i in I:
        z = columns(b)[i]
        L = [a & ~z for a in L] + [a & z for a in L]
    return tuple(L)

@lru_cache(256)
def fours(B):
    return [(i,j,k,l,code(B,(i,j,k,l)),groups(len(B),(i,j,k,l)))
            for i,j,k,l in combinations(range(len(B)),4)]

@lru_cache(8192)
def legal(B):
    # Bit m iff one new vertex of mask m is possible on this core.
    if not B:
        return 1
    parent,x = B[:-1],B[-1]
    lo = hi = legal(parent)
    for i,j,k,l,s,grp in fours(parent):
        proj = ((x>>i)&1) | (((x>>j)&1)<<1) | (((x>>k)&1)<<2) | (((x>>l)&1)<<3)
        for t in bad.get(s | (proj<<6), ()):
            if t & 16:
                hi &= ~grp[t & 15]
            else:
                lo &= ~grp[t]
    z = lo | (hi << (1 << len(parent)))
    return z & ~1 if len(B) == 6 else z

assert legal(base).bit_count() == 86

@lru_cache(2048)
def nb(B):
    adj = [a | (1 << i) for i,a in enumerate(B)]
    for i,a in enumerate(B):
        for j in bits(a):
            adj[j] |= 1 << i
    return tuple(adj)

@lru_cache(1024)
def destinations(B,C):
    N = nb(B)
    H = columns(len(B))
    ds = sorted({tuple(sorted(d)) for d in product(*(tuple(bits(N[c])) for c in C))})
    return [(d, N[a]|N[b]|N[c], H[a]|H[b]|H[c]) for d in ds
            for a,b,c in [d] if d != C]

def replies(B,C,r):
    n = len(B)
    old = nb(B)[r]
    new = legal(B) & columns(n)[r]
    out = []
    for d,cover,hit in destinations(B,C):
        a,b = old & ~cover, new & ~hit
        out.append((a.bit_count()+b.bit_count(), bool(a & (1<<r)), d, a, b))
    return sorted(out)

class Limit(Exception):
    pass

deadline = 0
calls = 0

@lru_cache(200000)
def win(B,C,r,h):
    global calls
    calls += 1
    if monotonic() >= deadline:
        raise Limit()
    if any(nb(B)[v] & (1 << r) for v in C):
        return ()  # immediate capture
    if h <= 1:
        return None
    opts = replies(B,C,r)
    if opts and opts[0][0] == 0:
        return opts[0][2]
    if h == 2:
        return None
    n = len(B)
    for _,_,d,old,new in opts:
        if all(win(B,d,q,h-1) is not None for q in bits(old)) and all(
            win(B+(t,),d,n,h-1) is not None for t in bits(new)
        ):
            return d
    return None

def starts(C):
    a,b,c = C
    N,H = nb(base),columns(7)
    old = 127 & ~(N[a]|N[b]|N[c])
    new = legal(base) & ~(H[a]|H[b]|H[c])
    return [(base,r) for r in bits(old)] + [(base+(t,),7) for t in bits(new)]

# Distinct starting triples up to the four planted-core symmetries.
def canonical(C):
    return min(tuple(sorted(6 if v == 6 else (sgn*v+offset)%6 for v in C))
               for sgn in (-1,1) for offset in (0,3))
Cs = sorted({canonical(c) for c in combinations(range(7),3)},
            key=lambda c:(len(starts(c)),c))
print("root cases: (cop placement, initially unthreatened robber descriptions)",
      [(c,len(starts(c))) for c in Cs],flush=True)

def certificate(C,h):
    bydepth = Counter()
    leaves = Counter()
    rootmoves = []
    def walk(B,c,r,left):
        d = win(B,c,r,left)
        assert d not in (None,())
        bydepth[h-left] += 1
        n = len(B)
        _,_,_,old,new = next(o for o in replies(B,c,r) if o[2]==d)
        if not (old or new):
            leaves[h-left] += 1
        for q in bits(old):
            walk(B,d,q,left-1)
        for t in bits(new):
            walk(B+(t,),d,n,left-1)
        return d
    for B,r in starts(C):
        rootmoves.append((("pin",r) if r<7 else ("mask",B[-1]),walk(B,C,r,h)))
    print("ALL-ORDERS CERTIFICATE: placement",C,"capture within cop turns",h,
          "root moves",rootmoves,"strategy nodes by depth",dict(bydepth),
          "nodes whose move covers all replies",dict(leaves),flush=True)

end = monotonic()+249
found = False
for h in (2,3,4,5,6):
    scores = []
    for C in Cs:
        if monotonic() >= end or found:
            break
        deadline = min(end,monotonic()+{2:3,3:5,4:7,5:10,6:12}[h])
        ls = starts(C)
        resolved = 0
        finished = True
        try:
            for B,r in ls:
                resolved += win(B,C,r,h) is not None
        except Limit:
            finished = False
        scores.append((C,resolved,len(ls),finished))
        if finished and resolved == len(ls):
            deadline = float("inf")
            certificate(C,h)
            found = True
            break
    print("horizon",h,"(placement, certified starts, total starts, completed):",
          scores,"cumulative state evaluations",calls,flush=True)
    if found or monotonic() >= end:
        break
    rank = {c:(not done,total-good,total) for c,good,total,done in scores}
    Cs.sort(key=lambda c:rank[c])
```
