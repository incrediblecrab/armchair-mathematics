```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import cache, lru_cache
from collections import Counter
from time import monotonic

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def append(g,m):
    return tuple(a | (((m>>v)&1)<<len(g)) for v,a in enumerate(g))+(m,)

H = tuple((1<<((i-1)%6)) | (1<<((i+1)%6)) for i in range(6))
ROOT = (1,2,3)
OPEN = ((0,2,4),(0,1,2),(2,3,4))

# Independently audit the smaller obstruction from the role search, including
# whether confinement fails via actual entry into a zero-mask vertex.
def audit(sig):
    g = H
    for m in sig:
        g = append(g,m)
    n = len(g)
    N = tuple(a|(1<<i) for i,a in enumerate(g))
    U = (1<<n)-1
    zero = sum(1<<v for v in range(6,n) if not g[v]&63)
    count = 0
    for S in combinations(range(n),6):
        s = sum(1<<v for v in S)
        if sorted((g[v]&s).bit_count() for v in S)!=[1,1,2,2,2,2]:
            continue
        a = 1<<S[0]
        for _ in range(5):
            for v in tuple(bits(a)):
                a |= g[v]&s
        count += a==s
    seen = 1
    for _ in range(n):
        for v in tuple(bits(seen)):
            seen |= g[v]
    assert seen==U and count==0
    print("Explicit audit: order, six-subsets, P6 count, zero vertices:",
          n, sum(1 for _ in combinations(range(n),6)),count,tuple(bits(zero)),flush=True)
    for k,off in ((3,0),(3,1),(3,3),(2,2),(1,1)):
        f = 6 if not off else n
        P = tuple(C for C in combinations_with_replacement(range(f),k)
                  if sum(v>=6 for v in C)<=off)
        ix = {C:i for i,C in enumerate(P)}
        M = []
        safe = []
        for C in P:
            d = 0
            for v in C:
                d |= N[v]
            safe.append(U&~d)
            M.append(tuple(sorted({ix[D] for t in product(*(tuple(bits(N[v]&((1<<f)-1))) for v in C))
                                   if (D:=tuple(sorted(t))) in ix})))
        def expand(W):
            near = {}
            for s in set(W):
                a = 0
                for v in bits(s):
                    a |= N[v]
                near[s] = a
            return [near[s] for s in W]
        W = safe[:]
        rootrank = None
        firstwin = None
        h = 1
        while True:
            z = expand(W)
            if k==3 and rootrank is None:
                d = next((d for d in M[ix[ROOT]] if not z[d]&32),None)
                if d is not None:
                    rootrank,firstwin = h+1,P[d]
            L = []
            for i,s in enumerate(W):
                for d in M[i]:
                    s &= z[d]
                    if not s:
                        break
                L.append(s)
            if L==W:
                break
            W = L
            h += 1
        print("  cops/off limit",k,off,"placements/fixed states/min",len(P),
              sum(s.bit_count() for s in W),min(s.bit_count() for s in W),
              "forced rank and a winning opening",rootrank,firstwin,flush=True)
        if k==3 and not off:
            print("  pincer/left/right repeatably safe first replies:",
                  [tuple(bits(W[ix[D]]&N[5])) for D in OPEN],flush=True)
            R = [s&zero for s in safe]
            step = 0
            while not R[ix[ROOT]]&32:
                z = expand(R)
                L = []
                for i,s in enumerate(safe):
                    for d in M[i]:
                        s &= z[d]
                        if not s:
                            break
                    L.append(s|R[i])
                if R==L:
                    break
                R = L
                step += 1
            print("  robber moves sufficient to FORCE a zero (None if not forced):",
                  step if R[ix[ROOT]]&32 else None,flush=True)
        if k==2:
            print("  first dominating pair:",next((C for C,s in zip(P,safe) if not s),None),flush=True)

audit((42,64,244,498,1001,2028,1638,5733,15706,32729,64854,131029,228173,442323,1014603))

def code(g,S):
    return sum(((g[v]>>w)&1)<<j for j,(v,w) in enumerate(combinations(S,2)))

bad1,bad2 = {},{}
for p in permutations(range(6)):
    if p[0]>=p[-1]:
        continue
    a = [0]*6
    for v,w in zip(p,p[1:]):
        a[v] |= 1<<w
        a[w] |= 1<<v
    bad1.setdefault(code(a,range(5)),set()).add(a[5])
    if a[4]&32:
        bad2.setdefault((code(a,range(4)),a[4]&15),set()).add(a[5]&15)

@cache
def planes(n):
    U = (1<<(1<<n))-1
    return tuple((U//((1<<(1<<v))+1))<<(1<<v) for v in range(n))

@cache
def classes(n,S):
    c = [(1<<(1<<n))-1]
    for v in S:
        b = planes(n)[v]
        c = [a&~b for a in c]+[a&b for a in c]
    return c

@lru_cache(2048)
def types(g):
    n = len(g)
    ok = (1<<(1<<n))-1
    for S in combinations(range(n),5):
        d = bad1.get(code(g,S))
        if d:
            cl = classes(n,S)
            for x in d:
                ok &= ~cl[x]
    return ok

def append_choices(g,L):
    ok = types(g)
    return [append(g,m) for m in L if (ok>>m)&1]

# Two different gateway labels p,q are present. Either the representatives
# have a common zero neighbor, or they have two private witnesses. In the
# latter case both possibilities for adjacency of the witnesses are tested.
@cache
def pinned(p,q):
    one = append(H,p)
    out = []
    for g in append_choices(one,(q,q+64)):
        out += append_choices(g,(192,))
        for g1 in append_choices(g,(64,)):
            out += append_choices(g1,(128,128+512))
    return out

@lru_cache(28)
def geometry(g):
    n = len(g)
    ok = types(g)
    edges = [0]*(1<<n)
    for m in bits(ok):
        edges[m] = ok
    for S in combinations(range(n),4):
        h,cl = code(g,S),classes(n,S)
        for a in range(16):
            ban = sum(cl[b] for b in bad2.get((h,a),()))
            if ban:
                for m in bits(cl[a]&ok):
                    edges[m] &= ~ban
    P = tuple(combinations_with_replacement(range(n),3))
    ix = {C:i for i,C in enumerate(P)}
    M = [tuple({ix[tuple(sorted(t))] for t in product(
        *(tuple(bits(g[v]|(1<<v))) for v in C))}) for C in P]
    roots = [(ix[tuple(sorted(((i-1)%6,i,(i+1)%6)))],1<<((i+3)%6)) for i in range(6)]
    return edges,P,M,roots

def solve(g,A):
    n = len(g)
    edges,P,M,roots = geometry(g)
    ok = types(g)
    zeros = barred = 0
    for m in bits(types(g)):
        if not m&63:
            if any(g[v]&63 and (g[v]&63) not in A for v in bits(m)):
                ok &= ~(1<<m)
            else:
                zeros |= 1<<m
        elif (m&63) not in A:
            if any(not (g[v]&63) for v in bits(m) if v>=6):
                ok &= ~(1<<m)
            else:
                barred |= 1<<m
    N = [a|(1<<i) for i,a in enumerate(g)]+[0]*(1<<n)
    for m in bits(ok):
        x = edges[m]&ok
        if not m&63:
            x &= ~barred
        elif (m&63) not in A:
            x &= ~zeros
        N[n+m] = m | ((x|(1<<m))<<n)
        for v in bits(m):
            N[v] |= 1<<(n+m)
    U = ((1<<n)-1)|(ok<<n)
    W = [U & ~(N[a]|N[b]|N[c]) for a,b,c in P]
    rank = [None]*6
    h = 1
    while True:
        near = {}
        for s in set(W):
            a = 0
            for v in bits(s):
                a |= N[v]
            near[s] = a
        z = [near[s] for s in W]
        L = []
        for i,s in enumerate(W):
            for d in M[i]:
                s &= z[d]
                if not s:
                    break
            L.append(s)
        h += 1
        for j,(i,r) in enumerate(roots):
            if rank[j] is None and not L[i]&r:
                rank[j] = h
        if all(rank) or L==W:
            return rank
        W = L

sym = [tuple((a+d*i)%6 for i in range(6)) for a in range(6) for d in (-1,1)]
def image(m,p):
    return sum(1<<p[v] for v in bits(m))
hard = {9,18,36,21,42}
gate = {m for m in bits(types(H)) if m and (types(append(H,m))>>64)&1}
easy = gate-hard
pairs = sorted({min((image(a,p),image(b,p)) for p in sym) for a,b in product(hard,easy)})
print("Mixed pairs: labeled / dihedral orbits",len(hard)*len(easy),len(pairs),flush=True)
end = monotonic()+219
# First certify every actual two-label mixed support if possible. Then test
# whether the same two witnesses suffice when OTHER hard or easy labels can
# also be gateways. Positive results are sufficient in arbitrary graph order.
for regime in ("exact pair","other hard allowed","other easy allowed","all allowed"):
    summary = Counter()
    failures = []
    for a,b in pairs:
        if monotonic()>end:
            break
        allowed = {a,b}
        if regime in ("other hard allowed","all allowed"):
            allowed |= hard
        if regime in ("other easy allowed","all allowed"):
            allowed |= easy
        rows = [solve(g,allowed) for g in pinned(a,b)]
        assert rows
        ranks = [None if any(r[i] is None for r in rows) else max(r[i] for r in rows)
                 for i in range(6)]
        summary[None if None in ranks else max(ranks)] += 1
        if None in ranks:
            failures.append((a,b,tuple(i for i,v in enumerate(ranks) if v is None)))
        if regime=="exact pair":
            print("  actual pair",(a,b),"core count",len(rows),"capture bounds",ranks,flush=True)
    print(regime,"all-orientation bound histogram",dict(summary),
          "of",len(pairs),"mixed pair orbits; uncertified orientations",failures,flush=True)
    if monotonic()>end:
        break
```
