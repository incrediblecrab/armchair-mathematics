```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
import time

# Test an entire order-independent subcase: the whole dominating biclique D
# has four vertices. If three cops fail, each v in D has a private neighbor
# outside D, since D-{v} dominates D but cannot dominate the whole graph.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(g,m):
    b = 1 << len(g)
    return tuple(x | (b if m >> i & 1 else 0) for i,x in enumerate(g)) + (m,)

def p6(g):
    def dfs(v,avail,k):
        opt = g[v] & avail
        if k == 5:
            return bool(opt)
        return any(dfs(i,avail & ~g[v],k+1) for i in bits(opt))
    return any(dfs(i,((1<<len(g))-1) ^ (1<<i),1) for i in range(len(g)))

def tab(k):
    out = {}
    for p in permutations(range(6)):
        if p[0] > p[-1]:
            continue
        def e(i,j): return abs(p.index(i)-p.index(j)) == 1
        key = sum(int(e(i,j))<<a for a,(i,j) in enumerate(combinations(range(k),2)))
        x = sum(int(e(i,k))<<i for i in range(k))
        if k == 5:
            out.setdefault(key,set()).add(x)
        elif e(4,5):
            out.setdefault(key,{}).setdefault(x,set()).add(sum(int(e(i,5))<<i for i in range(k)))
    return out
P,Q = tab(5),tab(4)

def blocks(g,k,table,inc,U):
    for sub in combinations(range(len(g)),k):
        key = sum(((g[v]>>w)&1)<<i for i,(v,w) in enumerate(combinations(sub,2)))
        if key in table:
            b = [U]
            for v in sub:
                b = [x&~inc[v] for x in b]+[x&inc[v] for x in b]
            yield b,table[key]

@lru_cache(maxsize=6)
def raw(n):
    U = (1<<(1<<n))-1
    return U,[U//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]

def arena(g,D):
    n = len(g)
    U,inc = raw(n)
    V = U
    for b,p in blocks(g,5,P,inc,U):
        for x in p:
            V &= ~b[x]
    T = [t for t in bits(V) if t&D]
    U = (1<<len(T))-1
    inc = [sum(1<<j for j,t in enumerate(T) if t>>v&1) for v in range(n)]
    E = [U]*len(T)
    for b,p in blocks(g,4,Q,inc,U):
        for x,ys in p.items():
            bad = 0
            for y in ys:
                bad |= b[y]
            if bad:
                ok = ~bad
                for j in bits(b[x]):
                    E[j] &= ok
    N = [(g[v]|(1<<v))|(inc[v]<<n) for v in range(n)]
    N += [t|((e|(1<<j))<<n) for j,(t,e) in enumerate(zip(T,E))]
    return T,N

@lru_cache(maxsize=8)
def moves(g):
    H = [tuple(bits(row|(1<<i))) for i,row in enumerate(g)]
    C = list(combinations_with_replacement(range(len(g)),3))
    idx = {c:j for j,c in enumerate(C)}
    M = [tuple(sorted({idx[tuple(sorted(t))] for t in product(*(H[i] for i in c))})) for c in C]
    return C,M

def solve(g,N,U=None):
    if U is None:
        U = (1<<len(N))-1
    C,M = moves(g)
    S = [U & ~(N[i]|N[j]|N[k]) for i,j,k in C]
    rnd = 0
    while all(S):
        cache = {}
        for s in set(S):
            d = 0
            for j in bits(s):
                d |= N[j]
                if (d&U)==U:
                    break
            cache[s] = d
        dil = [cache[s] for s in S]
        new = []
        for mv,s in zip(M,S):
            for j in mv:
                s &= dil[j]
                if not s:
                    break
            new.append(s)
        if new == S:
            break
        S = new
        rnd += 1
    return S,rnd

pairs = list(combinations(range(4),2))
def graph(code):
    return tuple(sum(1<<(j if i==v else i) for a,(i,j) in enumerate(pairs)
                     if v in (i,j) and code>>a&1) for v in range(4))
def relabel(code,p):
    return sum(((code>>pairs.index(tuple(sorted((p[i],p[j])))))&1)<<a
               for a,(i,j) in enumerate(pairs))
perms = list(permutations(range(4)))
seen = Counter()
for d in range(64):
    if min(relabel(d,p) for p in perms)!=d:
        continue
    Dg = graph(d)
    if not any(all((Dg[i] & (15^A)) == (15^A) for i in bits(A)) for A in range(1,15)):
        continue
    stab = [p for p in perms if relabel(d,p)==d]
    opened = []
    hist = Counter()
    children = Counter()
    for e in range(64):
        if min(relabel(e,p) for p in stab)!=e:
            continue
        g = Dg
        H = graph(e)
        for i in range(4):
            g = add(g,(1<<i)|((H[i]&((1<<i)-1))<<4))
        if p6(g):
            hist["induced-P6"] += 1
            continue
        T,N = arena(g,15)
        S,rnd = solve(g,N)
        if 0 in S:
            hist["empty:"+str(rnd)] += 1
            continue
        hist["open"] += 1
        # A seed-free fiber must contain at least one realized exterior type.
        # Prefer a small fiber; break ties by the number of automorphism orbits.
        auto = [p for p in stab if relabel(e,p)==e]
        def canon(t):
            return min(sum(((t>>(4*b+p[i]))&1)<<(4*b+i) for b in range(2) for i in range(4))
                       for p in auto)
        candidates = []
        for s in set(S):
            if s&255:
                continue
            reps = tuple(sorted({canon(T[j]) for j in bits(s>>8)}))
            candidates.append((len(reps),s.bit_count(),reps))
        if not candidates:
            opened.append((e,None))
            continue
        k,lab,reps = min(candidates)
        opened.append((e,(lab,k)))
        for t in reps:
            gg = add(g,t)
            assert not p6(gg)
            TT,NN = arena(gg,15)
            SS,r = solve(gg,NN)
            children["empty:"+str(r) if 0 in SS else "open"] += 1
    print("D mask",d,"sorted edge order",pairs,"private seeds",dict(hist),
          "open (private-edge mask,(fiber size,orbits))",opened,
          "one representative added",dict(children),flush=True)
```
