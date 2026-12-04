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
axes = (9,18,36)
alts = (21,42)
def code(g,S):
    return sum(((g[v]>>w)&1)<<j for j,(v,w) in enumerate(combinations(S,2)))

bad1,bad2 = {},{}
for p in permutations(range(6)):
    if p[0]>p[-1]:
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
    L = [(1<<(1<<n))-1]
    for v in S:
        b = planes(n)[v]
        L = [a&~b for a in L]+[a&b for a in L]
    return L

@lru_cache(12000)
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

@cache
def pins(T):
    gs = [H]
    for i,m in enumerate(T):
        gs = [append(g,b) for g in gs for u in range(1<<i)
              if (types(g)>>(b:=m+(u<<6)))&1]
    t = len(T)
    out = []
    for k in range(1,t+1):
        for S in combinations(range(1,1<<t),k):
            if any(not any((a>>j)&1 for a in S) for j in range(t)):
                continue
            if any(not any((a>>j)&1 and all(not (b>>j)&1 for b in S if b!=a)
                           for j in range(t)) for a in S):
                continue
            sub = gs
            for i,a in enumerate(S):
                sub = [append(g,b) for g in sub for u in range(1<<i)
                       if (types(g)>>(b:=(a<<6)+(u<<(6+t))))&1]
            out.extend(sub)
    return tuple(out)

@lru_cache(150)
def geometry(g):
    n = len(g)
    ok = types(g)
    e = [0]*(1<<n)
    for m in bits(ok):
        e[m] = ok
    for S in combinations(range(n),4):
        h,cl = code(g,S),classes(n,S)
        for a in range(16):
            ban = sum(cl[b] for b in bad2.get((h,a),()))
            if ban:
                for m in bits(cl[a]&ok):
                    e[m] &= ~ban
    ps = tuple(combinations_with_replacement(range(n),3))
    ix = {C:i for i,C in enumerate(ps)}
    mv = [tuple({ix[tuple(sorted(t))] for t in product(
        *(tuple(bits(g[v]|(1<<v))) for v in C))}) for C in ps]
    roots = [(ix[tuple(sorted(((i-1)%6,i,(i+1)%6)))],1<<((i+3)%6)) for i in range(6)]
    return e,ps,mv,roots

def solve(g,S):
    n = len(g)
    edges,ps,mv,roots = geometry(g)
    ok = types(g)
    z = 0
    nongate = 0
    for m in bits(types(g)):
        h = m&63
        if not h:
            if any(g[v]&63 and (g[v]&63) not in S for v in bits(m)):
                ok &= ~(1<<m)
            else:
                z |= 1<<m
        elif h not in S:
            if any(not (g[v]&63) for v in bits(m) if v>=6):
                ok &= ~(1<<m)
            else:
                nongate |= 1<<m
    A = [a|(1<<i) for i,a in enumerate(g)]+[0]*(1<<n)
    for m in bits(ok):
        e = edges[m]&ok
        if not m&63:
            e &= ~nongate
        elif (m&63) not in S:
            e &= ~z
        A[n+m] = m | ((e|(1<<m))<<n)
        for v in bits(m):
            A[v] |= 1<<(n+m)
    U = ((1<<n)-1)|(ok<<n)
    W = [U & ~(A[a]|A[b]|A[c]) for a,b,c in ps]
    rank = [None]*6
    h = 1
    while True:
        near = {}
        for s in set(W):
            a = 0
            for t in bits(s):
                a |= A[t]
            near[s] = a
        Z = [near[s] for s in W]
        L = []
        for i,s in enumerate(W):
            for d in mv[i]:
                s &= Z[d]
                if not s:
                    break
            L.append(s)
        h += 1
        for i,(u,r) in enumerate(roots):
            if rank[i] is None and not L[u]&r:
                rank[i] = h
        if all(rank) or L==W:
            return rank
        W = L

sym = [tuple((a+d*i)%6 for i in range(6)) for a in range(6) for d in (-1,1)]
def image(m,p):
    return sum(1<<p[v] for v in bits(m))
def act(S,p):
    return tuple(sorted(image(m,p) for m in S))
def combine(a,b):
    if a is None:
        return b
    if b is None:
        return a
    return min(a,b)

# Distinguish the set S of all gateway labels actually present from the
# much smaller set T of gateway labels the cops choose to name. Even when
# |S| is four or five, each T subset S is guaranteed in the SAME graph.
# A certificate for any one T suffices; its orientations transfer under
# symmetries preserving S. This does not manufacture witnesses of absent types.
end = monotonic()+224
for na,nb in ((3,2),(2,2),(3,1),(2,1),(1,2),(1,1),(3,0),(2,0),(0,2),(1,0),(0,1)):
    S = tuple(sorted(axes[:na]+alts[:nb]))
    group = [p for p in sym if act(S,p)==S]
    best = [None]*6
    print("Exact gateway support",S,flush=True)
    for t in (1,2,3):
        for T in combinations(S,t):
            if min(act(T,p) for p in group)!=T:
                continue
            if monotonic()>end:
                break
            allr = []
            for g in pins(T):
                if monotonic()>end:
                    break
                allr.append(solve(g,S))
            if len(allr)!=len(pins(T)):
                print("  unfinished subcore family",T,len(allr),"of",len(pins(T)),flush=True)
                break
            r = [None if any(a[i] is None for a in allr) else max(a[i] for a in allr)
                 for i in range(6)]
            for p in group:
                for i in range(6):
                    best[p[i]] = combine(best[p[i]],r[i])
            print("  pins",T,"cover cores",len(allr),"certified orientation bounds",r,
                  "aggregate",best,flush=True)
            if all(best):
                break
        if all(best) or monotonic()>end:
            break
    print("RESULT",S,best,flush=True)
    if monotonic()>end:
        break
```
