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
def code(g,S):
    return sum(((g[v]>>w)&1)<<i for i,(v,w) in enumerate(combinations(S,2)))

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

gate = {m for m in bits(types(H)) if m and (types(append(H,m))>>64)&1}
hard = {9,18,36,21,42}
easy = gate-hard

# Pick one actual gateway of each designated type, and an inclusion-minimal
# set of their zero neighbors covering them. Enumerate EVERY allowed edge,
# including among selected zero witnesses; no claim that zeros are independent.
def pins(labels):
    t = len(labels)
    graphs = [H]
    for i,m in enumerate(labels):
        graphs = [append(g,b) for g in graphs for u in range(1<<i)
                  if (types(g)>>(b:=m+(u<<6)))&1]
    universe = (1<<t)-1
    for k in range(1,t+1):
        for S in combinations(range(1,1<<t),k):
            if any(not any((a>>j)&1 for a in S) for j in range(t)):
                continue
            if any(not any((a>>j)&1 and all(not (b>>j)&1 for b in S if b!=a)
                           for j in range(t)) for a in S):
                continue
            gs = graphs
            for i,a in enumerate(S):
                gs = [append(g,b) for g in gs for u in range(1<<i)
                      if (types(g)>>(b:=(a<<6)+(u<<(6+t))))&1]
            yield from gs

def board(g,allowed):
    n = len(g)
    ok = types(g)
    for m in tuple(bits(ok)):
        mh = m&63
        if not mh:
            if any((g[v]&63) and (g[v]&63) not in allowed for v in bits(m)):
                ok &= ~(1<<m)
        elif mh not in allowed and any((g[v]&63)==0 for v in bits(m) if v>=6):
            ok &= ~(1<<m)
    zero = sum(1<<m for m in bits(ok) if not m&63)
    non = sum(1<<m for m in bits(ok) if m&63 and (m&63) not in allowed)
    e = [0]*(1<<n)
    for m in bits(ok):
        e[m] = ok & (~non if not m&63 else ~zero if m&63 not in allowed else -1)
    for S in combinations(range(n),4):
        h,cl = code(g,S),classes(n,S)
        for a in range(16):
            ban = sum(cl[b] for b in bad2.get((h,a),()))
            if ban:
                for m in bits(cl[a]&ok):
                    e[m] &= ~ban
    A = [a|(1<<i) for i,a in enumerate(g)]+[0]*(1<<n)
    for m in bits(ok):
        A[n+m] = m | ((e[m]|(1<<m))<<n)
        for v in bits(m):
            A[v] |= 1<<(n+m)
    ps = tuple(combinations_with_replacement(range(n),3))
    ix = {C:i for i,C in enumerate(ps)}
    mv = [tuple({ix[tuple(sorted(t))] for t in product(
        *(tuple(bits(g[v]|(1<<v))) for v in C))}) for C in ps]
    universe = ((1<<n)-1)|(ok<<n)
    initial = [universe & ~(A[a]|A[b]|A[c]) for a,b,c in ps]
    return A,ps,ix,mv,initial

def solve(g,allowed):
    n = len(g)
    A,ps,ix,mv,W = board(g,allowed)
    # Extra sufficient winning positions from a different witnessed hole:
    # if every possible exterior vertex must see it, it is dominating.
    # This implies a globally winning placement by the dominating-C6
    # certificate; walking to it suffices from ANY cop configuration.
    # Record this shortcut separately from the directly computed ranks.
    univ = 0
    for v in range(n):
        univ |= A[v]
    univ |= sum(1<<(n+m) for m in bits(types(g)) if m==0)
    # Mask 0 always remains possible without a connectivity argument.
    assert (univ>>n)&1
    profiles = []
    for mid in range(6):
        def place(*offset):
            return ix[tuple(sorted((mid+j)%6 for j in offset))]
        profiles.append((1<<((mid+3)%6),place(-1,0,1),place(-2,0,2),
                         place(-2,-1,0),place(0,1,2)))
    rank = [[None]*4 for _ in profiles]
    turn = 1
    while True:
        near = {}
        for s in set(W):
            a = 0
            for t in bits(s):
                a |= A[t]
            near[s] = a
        Z = [near[s] for s in W]
        T = []
        for i,s in enumerate(W):
            for d in mv[i]:
                s &= Z[d]
                if not s:
                    break
            T.append(s)
        turn += 1
        for i,(b,u,*ds) in enumerate(profiles):
            if rank[i][0] is None and not T[u]&b:
                rank[i][0] = turn
            for j,d in enumerate(ds,1):
                if rank[i][j] is None and not Z[d]&b:
                    rank[i][j] = turn
        if T==W:
            return rank
        W = T

deadline = monotonic()+222
for labels in ((21,),(21,42),(9,21),(9,18,21),(9,21,42),(9,18,36)):
    cores = list(pins(labels))
    print("Selected gateway labels",labels,"all labeled cover cores",len(cores),
          "orders",dict(Counter(map(len,cores))),flush=True)
    regimes = [set(labels),set(labels)|easy]
    for allow in regimes:
        ranks = []
        for g in cores:
            if monotonic()>deadline:
                break
            ranks.append(solve(g,allow))
        if len(ranks)!=len(cores):
            print("Time cutoff; completed",len(ranks),"cores in this regime",flush=True)
            break
        stats = []
        for i in range(6):
            a = [r[i][0] for r in ranks]
            stats.append((sum(x is None for x in a),max((x for x in a if x),default=None)))
        print("  total allowed labels",len(allow),
              "by orientation (uncertified cores, worst certified turn)",stats,
              "middle 2 root rank histogram",dict(Counter(r[2][0] for r in ranks)),flush=True)
        for j,r in enumerate(ranks):
            if any(row[0] is None for row in r):
                g = cores[j]
                print("  first survivor core, earlier-neighbor masks",
                      tuple(g[v]&((1<<v)-1) for v in range(6,len(g))),
                      "middle 2 [root,pincer,L,R]",r[2],flush=True)
                break
    if monotonic()>deadline:
        break
```
