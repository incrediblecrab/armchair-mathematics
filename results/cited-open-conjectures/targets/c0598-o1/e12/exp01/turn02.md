```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def add(G,m):
    n = len(G)
    return tuple(g | (((m >> i) & 1) << n) for i,g in enumerate(G)) + (m,)

def has_p6(G):
    def dfs(x,avail,left):
        if not left:
            return True
        return any(dfs(y,avail & ~G[x],left-1) for y in bits(avail & G[x]))
    full = (1 << len(G))-1
    return any(dfs(x,full ^ (1 << x),5) for x in range(len(G)))

def patterns(k):
    out = {}
    for p in permutations(range(6)):
        A = [0]*6
        for i,j in zip(p,p[1:]):
            A[i] |= 1 << j
            A[j] |= 1 << i
        if k == 4 and not (A[4] >> 5 & 1):
            continue
        key = sum((A[i] >> j & 1) << h for h,(i,j) in enumerate(combinations(range(k),2)))
        ms = tuple(A[j] & ((1 << k)-1) for j in range(k,6))
        out.setdefault(key,set()).add(ms)
    return out

one,two = patterns(5),patterns(4)

def induced_key(G,sub):
    return sum((G[i] >> j & 1) << h for h,(i,j) in enumerate(combinations(sub,2)))

@lru_cache(None)
def classes(n,sub):
    out = [0]*(1 << len(sub))
    for m in range(1 << n):
        s = sum((m >> j & 1) << i for i,j in enumerate(sub))
        out[s] |= 1 << m
    return out

def domain(G):
    n = len(G)
    T = sum(1 << m for m in range(1 << n) if m & 15)
    for sub in combinations(range(n),5):
        c = classes(n,sub)
        for (u,) in one.get(induced_key(G,sub),()):
            T &= ~c[u]
    E = {t:T for t in bits(T)}
    for sub in combinations(range(n),4):
        c = classes(n,sub)
        for u,w in two.get(induced_key(G,sub),()):
            for t in bits(c[u] & T):
                E[t] &= ~c[w]
    return T,E

pairs = list(combinations(range(4),2))
def image(h,p):
    return sum((h >> i & 1) << pairs.index(tuple(sorted((p[x],p[y]))))
               for i,(x,y) in enumerate(pairs))

def seed(B,h):
    G = ()
    for i in range(4):
        G = add(G,sum(1 << j for j in range(i) if B >> pairs.index((j,i)) & 1))
    for i in range(4):
        G = add(G,(1 << i) | sum(1 << (4+j) for j in range(i)
                                    if h >> pairs.index((j,i)) & 1))
    return G

for name,B in [('diamond',62),('K4',63)]:
    group = [p for p in permutations(range(4)) if image(B,p)==B]
    totals,distances = Counter(),Counter()
    status = {}
    for h in range(64):
        if h != min(image(h,p) for p in group):
            continue
        G = seed(B,h)
        if has_p6(G):
            totals['P6 in seed'] += 1
            continue
        T,E = domain(G)
        n = len(G)
        mask = [T & classes(n,(i,))[1] for i in range(n)]
        failures,longer = [],[]
        for v in range(n):
            for x in range(n):
                if x == v or G[v] >> x & 1:
                    continue
                for a in range(n):
                    if a != x and not (G[a] >> x & 1):
                        # Replace x by C4, identifying x with a rim vertex.
                        # P6 is prime, so this substitution creates no P6.
                        distances[0] += 1
                        continue
                    safe = T & ~mask[v]
                    target = safe & ~mask[a]
                    frontier = safe & mask[x]
                    seen = frontier
                    for d in range(1,5):
                        if frontier & target:
                            break
                        nxt = 0
                        for t in bits(frontier):
                            nxt |= E[t]
                        frontier = nxt & safe & ~seen
                        seen |= frontier
                    else:
                        failures.append((v,x,a))
                        continue
                    distances[d] += 1
                    if d > 2:
                        longer.append((v,x,a,d))
        if failures:
            totals['closed even allowing new connectors'] += 1
            status[h] = ('closed',len(failures),failures[0])
        elif longer:
            totals['joint path check needed'] += 1
            status[h] = ('longer',len(longer),longer[0])
        else:
            totals['all individual obligations extend exactly'] += 1
            status[h] = ('individual extensions',)
    print(name, dict(totals), 'distance counts',sorted(distances.items()))
    print('private-edge masks and outcomes:',status)
```
