```python
from itertools import product, combinations
from functools import cache
from collections import defaultdict

def canon(a):
    d = {}
    return tuple(d.setdefault(x, len(d)) for x in a)

states = sorted({canon(a) for a in product(range(4), repeat=6)})
idx = {a: i for i, a in enumerate(states)}
zero = idx[(0,)*6]

@cache
def rows(mask):
    pos = [i for i in range(7) if mask >> i & 1]
    need = min(len(pos), 3)
    return tuple(tuple(idx[canon((a+(c,))[1:])] for c in range(4)
                       if len({(a+(c,))[i] for i in pos}) >= need)
                 for a in states)

@cache
def bitrows(m):
    return tuple(sum(1 << i for i in set(r)) for r in rows(m))

@cache
def advance(s, m):
    r = bitrows(m)
    out = 0
    while s:
        b = s & -s
        out |= r[b.bit_length()-1]
        s ^= b
    return out

@cache
def endmask(m, k):
    pos = [k+i-3 for i in range(7) if m >> i & 1]
    assert all(0 <= i < 6 for i in pos)
    return sum(1 << b for b, a in enumerate(states)
               if len({a[i] for i in pos}) >= min(3, len(pos)))

def sweep(M, count=False):
    n = len(M)
    # Six initial padding slots; no neighborhood ever refers to padding.
    S = {zero: 1} if count else 1 << zero
    for t in range(n):
        m = 0 if t < 3 else M[t-3]
        if count:
            D = defaultdict(int)
            for i, v in S.items():
                for j in rows(m)[i]:
                    D[j] += v
            S = D
        else:
            S = advance(S, m)
    good = (1 << len(states))-1
    for j in range(n-3, n):
        good &= endmask(M[j], j-(n-6))
    if count:
        return sum(v for i, v in S.items() if good >> i & 1)
    return (good & S).bit_count()

def masklist(n, edges):
    M = [0]*n
    for u,v in edges:
        assert 1 <= v-u <= 3
        M[u] |= 1 << (3+v-u)
        M[v] |= 1 << (3+u-v)
    return M

def stack(n):
    E = {(u,v) for u in range(n) for v in range(u+1,min(n,u+4))}
    F = [(0,1,2), (n-3,n-2,n-1)]
    for i in range(n-3):
        F.extend([(i,i+1,i+3),(i,i+2,i+3)])
    inc = defaultdict(list)
    for k,f in enumerate(F):
        for e in combinations(f, 2):
            inc[e].append(k)
    assert set(inc) == E and all(len(x)==2 for x in inc.values())
    A = [[] for _ in F]
    for (u,v),(x,y) in inc.items():
        A[x].append((y,u,v))
        A[y].append((x,u,v))
    return E,F,A

E,_,_ = stack(5)
E.remove((1,2))
W = masklist(5,E)
brute = [c for c in product(range(4), repeat=5)
         if all(len({c[w] for w in range(5) if tuple(sorted((v,w))) in E})
                >= min(3, sum(v in e for e in E)) for v in range(5))]
proper = sum(all(c[u]!=c[v] for u,v in E) for c in brute)
print("wheel: sweep, brute, proper, example =", sweep(W,True),len(brute),proper,brute[0])
assert sweep(W,True) == len(brute) == 96 and proper == 0

def exhaust(n):
    E,F,A = stack(n)
    M = masklist(n,E)
    paths = 0
    best = len(states)+1
    bestpath = ()
    def dfs(start, end, used, path):
        nonlocal paths, best, bestpath
        if end > start:
            paths += 1
            q = sweep(M)
            if q < best:
                best, bestpath = q, path
            if q == 0:
                print("EMPTY", n, "faces", [F[i] for i in path],
                      "surviving edges", sorted((u,v) for u,v in E if M[u] >> (3+v-u)&1),
                      "exact labeled count", sweep(M,True), flush=True)
                return True
        for y,u,v in A[end]:
            if not (used >> y & 1):
                a,b = 1 << (3+v-u),1 << (3+u-v)
                M[u] ^= a
                M[v] ^= b
                if dfs(start, y, used | (1 << y), path+(y,)):
                    return True
                M[u] ^= a
                M[v] ^= b
        return False
    for x in range(len(F)):
        if dfs(x,x,1 << x,(x,)):
            return True
    print("n, nonempty undirected simple dual paths, min final support (color orbits), attaining face IDs:",
          n, paths, best, bestpath, flush=True)
    return False

for n in range(4,12):
    if exhaust(n):
        break
```
