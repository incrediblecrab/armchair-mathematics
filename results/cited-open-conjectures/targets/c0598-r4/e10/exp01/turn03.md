```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic

start = monotonic()
v, x, y, r = 6, 7, 8, 9

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def mask(it):
    return sum(1 << i for i in it)

def edge(g, i, j):
    g[i] |= 1 << j
    g[j] |= 1 << i

def extend(g, s):
    return tuple(a | (((s >> i) & 1) << len(g)) for i, a in enumerate(g)) + (s,)

def p6(g):
    def dfs(i, left, d):
        if d == 6:
            return True
        return any(dfs(j, left & ~g[i], d+1) for j in bits(g[i] & left))
    return any(dfs(i, ((1 << len(g))-1) ^ (1 << i), 1) for i in range(len(g)))

@lru_cache(None)
def coord(n, j):
    w = 1 << j
    return ((1 << w)-1) * (((1 << (1 << n))-1) // ((1 << (2*w))-1)) << w

@lru_cache(50000)
def cube(n, S, T):
    a = (1 << (1 << n))-1
    for j in bits(S):
        a &= coord(n, j) if T >> j & 1 else ~coord(n, j)
    return a

@lru_cache(None)
def subsets5(n, last):
    return [(I, mask(I)) for I in combinations(range(n), 5) if not last or I[-1] == n-1]

def domain(g, old=None):
    n = len(g)
    a = (1 << (1 << n))-1 if old is None else old | (old << (1 << (n-1)))
    for I, S in subsets5(n, old is not None):
        deg = [(g[i] & S).bit_count() for i in I]
        if max(deg) > 2 or sum(deg) not in (6, 8):
            continue
        unseen, comps = S, []
        while unseen:
            C, front = 0, unseen & -unseen
            while front:
                C |= front
                nxt = 0
                for j in bits(front):
                    nxt |= g[j]
                front = nxt & S & ~C
            unseen &= ~C
            comps.append(tuple(i for i in bits(C) if (g[i] & C).bit_count() < 2))
        if len(comps) <= 2 and all(comps):
            for ends in product(*comps):
                a &= ~cube(n, S, mask(ends))
    return a

def sides(n):
    E = list(combinations(range(n), 2))
    ans, seen = [], set()
    for b in range(1 << len(E)):
        g = [0]*n
        for e in bits(b):
            edge(g, *E[e])
        for t in range(1 << n):
            if t.bit_count() < 2 or any(not t & ~(g[i] | 1 << i) for i in bits(t)):
                continue
            key = tuple(g), t
            if key in seen:
                continue
            aut = []
            for f in permutations(range(n)):
                h = [0]*n
                for i in range(n):
                    h[f[i]] = mask(f[j] for j in bits(g[i]))
                kk = tuple(h), mask(f[j] for j in bits(t))
                seen.add(kk)
                if kk == key:
                    aut.append(f)
            ans.append((g, t, aut))
    return ans

def roots(m):
    l = 6-m
    U, V = sides(m), sides(l)
    for h, (a, t, au) in enumerate(U):
        for k, (b, w, bu) in enumerate(V):
            if m == l and k < h:
                continue
            trans = []
            for f, e in product(au, bu):
                trans.append([1 << (f[i]*l + e[j]) for i in range(m) for j in range(l)])
                if m == l and h == k:
                    trans.append([1 << (e[j]*l + f[i]) for i in range(m) for j in range(l)])
            seen = set()
            for cross in range(1 << (m*l)):
                if cross in seen:
                    continue
                ds = list(bits(cross))
                seen.update(sum(tr[d] for d in ds) for tr in trans)
                g = list(a) + [u << m for u in b] + [0]*4
                for d in ds:
                    edge(g, d//l, m+d%l)
                for i in range(6):
                    edge(g, i, x if i < m else y)
                for i in bits(t | w << m):
                    edge(g, r, i)
                edge(g, v, x)
                edge(g, v, y)
                yield tuple(g)

def covers(g):
    touch = g[r] & 63
    return [(p,q) for p in bits(g[x] | 1 << x) for q in bits(g[y] | 1 << y)
            if ((1 << p) | (1 << q)) & touch and
            not touch & ~(g[p] | g[q] | 1 << p | 1 << q)]

def typed(n, yes, no):
    return 0 if yes & no else cube(n, yes | no, yes)

@lru_cache(None)
def req(n, p, q):
    avoid = (1 << p) | (1 << q)
    return (typed(n, mask([x,y,r]), avoid | 1 << v),
            typed(n, mask([v,r]), avoid | 1 << x),
            typed(n, mask([v,r]), avoid | 1 << y))

todo = []
for m in (4, 3):
    cnt, hist = Counter(), Counter()
    for g in roots(m):
        cnt['all_orbits'] += 1
        if p6(g):
            continue
        cnt['P6_free'] += 1
        pairs = covers(g)
        hist[len(pairs)] += 1
        if not pairs:
            cnt['no_certified_cover_retained'] += 1
            todo.append((m,g,[],None))
            continue
        ok = domain(g)
        if cnt['P6_free'] <= 2:
            assert all(bool(ok >> s & 1) == (not p6(extend(g,s))) for s in range(1024))
        if all(all(ok & a for a in req(10,p,q)) for p,q in pairs):
            cnt['passed_separate_domains'] += 1
            todo.append((m,g,pairs,ok))
        else:
            cnt['excluded_separate_domains'] += 1
    print('split', (m,6-m), dict(cnt), 'certified-cover histogram', sorted(hist.items()), flush=True)

def joint(g, pairs, ok):
    @lru_cache(512)
    def after_z(z):
        return domain(extend(g,z), ok)
    @lru_cache(512)
    def after_ze(z,e):
        return domain(extend(extend(g,z),e), after_z(z))
    def possible(p,q):
        Z, X, Y = (ok & u for u in req(10,p,q))
        _, X1, Y1 = req(11,p,q)
        for z in bits(Z):
            d = after_z(z)
            if d & X1 & Y1:
                return True
            A, B = d & X1, d & Y1
            if not (A and B):
                continue
            if A.bit_count() > B.bit_count():
                A, B = B, A
            B |= B << (1 << 11)
            for e in bits(A):
                if after_ze(z,e) & B:
                    return True
        return False
    pairs = sorted(pairs, key=lambda pq: min((ok & u).bit_count() for u in req(10,*pq)))
    return all(possible(p,q) for p,q in pairs)

kept = {4:[],3:[]}
jointcnt = {4:Counter(),3:Counter()}
for m,g,pairs,ok in sorted(todo, key=lambda t: (len(t[2]),t[0])):
    if not pairs:
        kept[m].append(g)
        continue
    if monotonic()-start > 245:
        jointcnt[m]['untested'] += 1
        continue
    if joint(g,pairs,ok):
        jointcnt[m]['each_pair_has_a_joint_triple'] += 1
        kept[m].append(g)
    else:
        jointcnt[m]['excluded_by_one_joint_triple'] += 1
for m in (4,3):
    print('split', (m,6-m), 'joint', dict(jointcnt[m]),
          'retained including no-cover', len(kept[m]),
          'first three adjacency vectors', kept[m][:3], flush=True)
print('seconds', round(monotonic()-start,2))
```
