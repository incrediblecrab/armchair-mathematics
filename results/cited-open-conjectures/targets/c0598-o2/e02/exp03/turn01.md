```python
from itertools import product
from collections import Counter

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def setup(q):
    V = list(product(range(3), range(3), range(3), range(q)))
    idx = {v: i for i, v in enumerate(V)}
    n = len(V)
    M = [[idx[((a+x)%3, (b+y)%3, (c+z+a*y)%3, (d+w)%q)]
          for x,y,z,w in V] for a,b,c,d in V]
    inv = [row.index(0) for row in M]
    u = idx[1,0,0,0]
    conj = [M[M[u][i]][inv[u]] if q == 2 else i for i in range(n)]
    blocks = []
    used = {0}
    for i in range(1,n):
        if i in used:
            continue
        block, stack = {i}, [i]
        while stack:
            j = stack.pop()
            for h in (inv[j], conj[j]):
                if h not in block:
                    block.add(h)
                    stack.append(h)
        used.update(block)
        blocks.append(frozenset(block))
    assert len(blocks) == (13 if q == 1 else 15)
    owner = {b:i for i,b in enumerate(blocks)}
    perms = set()
    for A,B,C,D in product(range(3), repeat=4):
        det = (A*D-B*C)%3
        if not det or (q == 2 and C != 0):
            continue
        for h,j in product(range(3), repeat=2):
            f = []
            for a,b,c,d in V:
                x,y = (A*a+B*b)%3, (C*a+D*b)%3
                z = (det*(c-2*a*b)+h*a+j*b+2*x*y)%3
                f.append(idx[x,y,z,d])
            assert len(set(f)) == n
            assert all(f[M[s][t]] == M[f[s]][f[t]] for s in range(n) for t in range(n))
            perms.add(tuple(owner[frozenset(f[s] for s in b)] for b in blocks))
    cols = [[sum(1 << M[g][s] for s in b) for g in range(n)] for b in blocks]
    return V, blocks, perms, cols

def connected(N):
    reached = frontier = 1
    while frontier:
        nb = 0
        for v in bits(frontier):
            nb |= N[v]
        frontier = nb & ~reached
        reached |= frontier
    return reached.bit_count() == len(N)

def path6(N):
    full = (1 << len(N))-1
    def dfs(v, allowed, left):
        choices = allowed & N[v]
        if left == 1:
            return (v, (choices & -choices).bit_length()-1) if choices else None
        new = allowed & ~(N[v] | (1 << v))
        for w in bits(choices):
            tail = dfs(w, new, left-1)
            if tail is not None:
                return (v,) + tail
        return None
    return dfs(0, full, 5)

def dom3(N):
    n = len(N)
    full = (1 << n)-1
    closed = [s | (1 << i) for i,s in enumerate(N)]
    miss = full ^ closed[0]
    if not miss:
        return (0,)
    for a in range(1,n):
        if not (miss & ~closed[a]):
            return (0,a)
    for a in range(1,n):
        rem = miss & ~closed[a]
        for b in range(a+1,n):
            if not (rem & ~closed[b]):
                return (0,a,b)
    return None

for q in (1,2):
    V, blocks, perms, cols = setup(q)
    n = len(V)
    seen, counts, reps = set(), Counter(), Counter()
    survivors = []
    for mask in range(1 << len(blocks)):
        if mask in seen:
            continue
        ids = tuple(bits(mask))
        orbit = {sum(1 << p[i] for i in ids) for p in perms}
        assert mask in orbit and seen.isdisjoint(orbit)
        seen.update(orbit)
        N = [sum(cols[i][g] for i in ids) for g in range(n)]
        if not connected(N):
            outcome = "disconnected"
        else:
            path = path6(N)
            if path is not None:
                assert len(set(path)) == 6 and all(
                    ((N[v] >> path[j]) & 1) == (j == i+1)
                    for i,v in enumerate(path) for j in range(i+1,6))
                outcome = "induced_P6"
            else:
                dom = dom3(N)
                if dom is None:
                    outcome = "P6free_no_dominating_triple"
                    survivors.append((mask,len(orbit),N[0].bit_count()))
                else:
                    cover = 0
                    for a in dom:
                        cover |= N[a] | (1 << a)
                    assert cover.bit_count() == n
                    outcome = "P6free_gamma_" + str(len(dom))
        counts[outcome] += len(orbit)
        reps[outcome] += 1
    assert len(seen) == sum(counts.values()) == 1 << len(blocks)
    print("order", n, "block minima (vertex indices)", [min(b) for b in blocks])
    print("category: (labelled masks, automorphism representatives)",
          {k:(counts[k],reps[k]) for k in sorted(counts)})
    print("surviving representatives (mask, multiplicity, degree):", survivors, flush=True)
```
