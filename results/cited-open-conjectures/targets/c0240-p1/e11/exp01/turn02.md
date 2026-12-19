```python
from collections import Counter
from itertools import combinations, product
from math import gcd

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def rot(x, t, p):
    t %= p
    return ((x << t) & ((1 << p) - 1)) | (x >> (p - t))

def masks(D, n):
    S = set(D)
    p = next(t for t in range(1, n + 1)
             if all((x + t) % n in S for x in D))
    singles = [sum(1 << t for t in {(x-y) % p for y in D}) for x in D]
    a = [(1 << p) - 1]
    for b in singles:
        a += [v & b for v in a]
    assert len(a) == 1024 and all(v & 1 for v in a)
    return p, singles, Counter(a)

def threshold(pool, limit=2000):
    # A clique of weight >=1025 is the complement of a vertex cover
    # of the disjoint-mask graph of cost <=sum(weights)-1025.
    M = list(pool)
    w = list(map(pool.get, M))
    N = len(M)
    full = (1 << N) - 1
    pos = {}
    slices = [0] * max(w).bit_length()
    for i, a in enumerate(M):
        for t in bits(a):
            pos[t] = pos.get(t, 0) | (1 << i)
        for j in bits(w[i]):
            slices[j] |= 1 << i
    bad = []
    for a in M:
        v = 0
        for t in bits(a):
            v |= pos[t]
        bad.append(full ^ v)
    def weight(x):
        return sum((x & b).bit_count() << j for j,b in enumerate(slices))
    stack = [(full, sum(w)-1025)]
    nodes = 0
    while stack and nodes < limit:
        X, budget = stack.pop()
        nodes += 1
        while budget >= 0:
            best = -1
            changed = False
            for i in bits(X):
                nb = X & bad[i]
                if not nb:
                    continue
                cost = weight(nb)
                if cost > budget:
                    X ^= 1 << i
                    budget -= w[i]
                    changed = True
                    break
                if w[i] > budget:
                    X ^= nb
                    budget -= cost
                    changed = True
                    break
                score = cost * w[i]
                if score > best:
                    best, v, adj, loss = score, i, nb, cost
            if changed:
                continue
            if best < 0:
                return [M[i] for i in bits(X)], nodes
            stack.append((X ^ adj, budget-loss))
            X ^= 1 << v
            budget -= w[v]
    return (None if stack else False), nodes

def witness(D, n, p, selected):
    wanted = set(selected)
    holes = {}
    D = tuple(D)
    for t in range(p):
        block = [(x+t) % n for x in D]
        L = [(0, (1 << p)-1)]
        for x in block:
            pm = sum(1 << z for z in {(x-y) % p for y in D})
            L += [(h | (1 << x), a & pm) for h,a in L]
        for h,a in L:
            if a in wanted:
                holes[h] = a
    H = list(holes)[:1025]
    blocks = [sum(1 << ((x+t) % n) for x in D) for t in range(n)]
    assert len(H) == len(set(H)) == 1025
    for i,h in enumerate(H):
        for g in H[:i+1]:
            assert any(((h | g) & ~b) == 0 for b in blocks)
    print("VERIFIED n,D,1025 hole bitsets:", n, D, H, flush=True)
    raise SystemExit

def decide(D, n):
    p, single, W = masks(D,n)
    size = {a:a.bit_count() for a in W}
    local = {k:sum(v for a,v in W.items() if size[a] >= k)
             for k in set(size.values()) if 2 <= k < p}
    seen = set()
    advanced = unknown = nodes = 0
    for a in W:
        k = size[a]
        if k not in local or a in seen or k*local[k]-(k-1) <= 1024:
            continue
        seen.update(rot(a,-t,p) for t in bits(a))
        common = sum(1 for b in single if a & b == a)
        if k*local[k] - (k-1)*(1 << common) <= 1024:
            continue
        pool = {}
        for t in bits(a):
            for b,w in W.items():
                if size[b] >= k:
                    c = rot(b,t,p)
                    assert c not in pool or pool[c] == w
                    pool[c] = w
        if sum(pool.values()) <= 1024:
            continue
        advanced += 1
        answer, used = threshold(pool)
        nodes += used
        if answer is None:
            unknown += 1
        elif answer is not False:
            witness(D,n,p,answer)
    return (2 if unknown else int(advanced > 0)), nodes

def fibers(m,q):
    f = (1 << m) - 1
    shapes = [(tuple(bits(x)), (x & ~rot(x,1,m)).bit_count())
              for x in range(1, f+1) if x.bit_count() <= 10-m-q+1]
    def gen(left, pts, runs, acc):
        if not left:
            if not pts:
                yield tuple(acc)
            return
        for s,r in shapes:
            if r <= runs and len(s) <= pts-left+1:
                yield from gen(left-1,pts-len(s),runs-r,acc+[s])
    return list(gen(q,10-m,3,[]))

def orbit(D, m, P):
    n = m*P
    S = set(D)
    full = [a for a in range(P) if all(a+j*P in S for j in range(m))]
    for u in range(1,n):
        if gcd(u,n) != 1 or u % m not in (1,m-1):
            continue
        for a in full:
            V = [(u*(x-a)) % n for x in D]
            for j in range(m):
                yield tuple(sorted((v+j*P) % n for v in V))

print("q<=2: all small target supports (not only the selected carry representatives)")
print("m q : (Q, labeled templates, marked affine classes, anchor exclusions, clique exclusions, pending, branch nodes)")
pending = []
for m in range(4,11):
    for q in range(3):
        F = fibers(m,q)
        if not F:
            continue
        rows = []
        for P in range(q+1, 3**q+1):
            seen = set()
            stats = Counter()
            raw = nodes = 0
            for A in combinations(range(1,P),q):
                for pat in F:
                    raw += 1
                    D = tuple(sorted(list(range(0,m*P,P)) +
                                     [a+j*P for a,s in zip(A,pat) for j in s]))
                    if D in seen:
                        continue
                    seen.update(orbit(D,m,P))
                    result, used = decide(D,m*P)
                    stats[result] += 1
                    nodes += used
                    if result == 2:
                        pending.append((m,P,D))
            assert raw == len(seen)
            rows.append((P,raw,sum(stats.values()),stats[0],stats[1],stats[2],nodes))
        print(m,q,":",rows,flush=True)
print("pending",len(pending),pending[:30])
```
