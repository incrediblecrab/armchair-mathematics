```python
from pathlib import Path
from itertools import permutations
import pickle, io, time

work = Path("biclique-9wrm2pfm")
src = r'''
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(g,m):
    b = 1 << len(g)
    return tuple(x | (b if m>>i&1 else 0) for i,x in enumerate(g)) + (m,)

# Tabulate the labelled induced P6s on a subset plus one or two new vertices.
def patterns(k):
    E = list(combinations(range(k),2))
    ans = {}
    for p in permutations(range(6)):
        if p[0] > p[-1]:
            continue
        def edge(i,j):
            return abs(p.index(i)-p.index(j)) == 1
        key = sum(int(edge(i,j))<<a for a,(i,j) in enumerate(E))
        x = sum(int(edge(i,k))<<i for i in range(k))
        if k == 5:
            ans.setdefault(key,set()).add(x)
        elif edge(4,5):
            y = sum(int(edge(i,5))<<i for i in range(k))
            ans.setdefault(key,{}).setdefault(x,set()).add(y)
    return ans
P1, PE = patterns(5), patterns(4)

def blocks(g,k,table,inc,U):
    for sub in combinations(range(len(g)),k):
        key = sum(((g[v]>>w)&1)<<i for i,(v,w) in enumerate(combinations(sub,2)))
        if key not in table:
            continue
        bs = [U]
        for v in sub:
            bs = [b & ~inc[v] for b in bs] + [b & inc[v] for b in bs]
        yield bs,table[key]

@lru_cache(maxsize=8)
def raw(n):
    U = (1 << (1<<n))-1
    return U, tuple((U//((1<<(1<<i))+1))<<(1<<i) for i in range(n))

def types(g):
    U,inc = raw(len(g))
    V = U
    for bs,patterns in blocks(g,5,P1,inc,U):
        for x in patterns:
            V &= ~bs[x]
    return list(bits(V))

def matrix(g,T):
    n = len(g)
    U = (1<<len(T))-1
    inc = [sum(1<<j for j,t in enumerate(T) if t>>v&1) for v in range(n)]
    E = [U]*len(T)
    for bs,patterns in blocks(g,4,PE,inc,U):
        for x,ys in patterns.items():
            if not bs[x]:
                continue
            bad = 0
            for y in ys:
                bad |= bs[y]
            if bad:
                ok = ~bad
                for j in bits(bs[x]):
                    E[j] &= ok
    return inc,E

def prep(g,A,B,pinned=0):
    # A and B are marked subsets of the (possibly larger) biclique.
    T = types(g)
    inc,E = matrix(g,T)
    possibleD = sum(1<<j for j,t in enumerate(T)
                    if not(t&pinned) and ((t&A)==A or (t&B)==B))
    keep = [j for j,t in enumerate(T) if t&(A|B) or E[j]&possibleD]
    n = len(g)
    F = sum(1<<j for j in keep)
    U = ((1<<n)-1) | (F<<n)
    N = [(g[v]|(1<<v)) | ((inc[v]&F)<<n) for v in range(n)]
    # A pass is always possible even if there is no edge between distinct
    # exterior representatives with the same trace.
    N += [t | (((E[j]&F)|(1<<j))<<n) if F>>j&1 else 0 for j,t in enumerate(T)]
    return T,U,N

@lru_cache(maxsize=24)
def placements(g):
    n = len(g)
    H = [tuple(bits(row|(1<<i))) for i,row in enumerate(g)]
    C = list(combinations_with_replacement(range(n),3))
    idx = {c:j for j,c in enumerate(C)}
    M = [tuple(sorted({idx[tuple(sorted(t))] for t in product(*(H[i] for i in c))}))
         for c in C]
    return C,M

def solve(g,U,N,allowed=None):
    n = len(g)
    if allowed is not None:
        U &= allowed
    C,M = placements(g)
    S = [U & ~(N[i]|N[j]|N[k]) for i,j,k in C]
    stats = []
    while True:
        stats.append((sum(s.bit_count() for s in S),sum(not s for s in S)))
        if not all(S):
            return C,S,stats
        dil = []
        cache = {}
        for s in S:
            if s not in cache:
                d = 0
                for j in bits(s):
                    d |= N[j]
                    if (d&U)==U:
                        break
                cache[s] = d
            dil.append(cache[s])
        new = []
        for mv,s in zip(M,S):
            for j in mv:
                s &= dil[j]
                if not s:
                    break
            new.append(s)
        if new == S:
            return C,S,stats
        S = new

def p6(g):
    def dfs(v,avail,k):
        opt = g[v]&avail
        if k==5:
            return bool(opt)
        return any(dfs(i,avail&~g[v],k+1) for i in bits(opt))
    return any(dfs(i,((1<<len(g))-1)^(1<<i),1) for i in range(len(g)))

def marks(h,cs):
    A = 1<<h
    B = A<<1
    for i,c in enumerate(cs,h+2):
        if c<2:
            A |= 1<<i
        else:
            B |= 1<<i
    return A,B
'''
assert work.is_dir(), "previous turn's saved seeds not available"
lib = work / "engine_v1.py"
with lib.open("x") as f:
    f.write(src)
exec(compile(src,str(lib),"exec"))
class Primitives(pickle.Unpickler):
    def find_class(self, module, name):
        raise ValueError("expected only primitive seed data")
seeds = Primitives(io.BytesIO((work/"seeds.pkl").read_bytes())).load()
for h,cs,g in seeds:
    if len(cs) != 1:
        continue
    start = time.monotonic()
    A,B = marks(h,cs)
    T,U,N = prep(g,A,B)
    n = len(g)
    assert T == [m for m in range(1<<n) if not p6(add(g,m))]
    # Independently cross-check possible edges, including equal types.
    from random import Random
    rand = Random(9348)
    live = list(bits(U>>n))
    for _ in range(200):
        i,j = rand.choice(live),rand.choice(live)
        if i!=j:
            assert bool(N[n+i]>>(n+j)&1) == (not p6(add(add(g,T[i]),T[j]|(1<<n))))
    C,S,stats = solve(g,U,N)
    choices = [(s.bit_count(),c) for s,c in zip(S,C) if not(s&((1<<n)-1))]
    print("rim,color",h,cs,"one-point/extendibly dominated types",len(T),len(live),
          "trace (states,empty fibers)",stats,
          "smallest seed-free fiber",min(choices,default=None),
          "seconds",round(time.monotonic()-start,2),flush=True)
```
