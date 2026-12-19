```python
from functools import cache
from itertools import combinations
from math import comb

def core_list(h):
    path = [(i, i+1) for i in range(h-1)]
    hubs = [path]
    for arms in {4: [(1,1,1)], 5: [(1,1,2)], 6: [(1,1,3), (1,2,2)]}[h]:
        edges, w = [], 1
        for length in arms:
            v = 0
            for _ in range(length):
                edges.append((v, w))
                v, w = w, w+1
        hubs.append(edges)
    if h == 6:
        hubs.append([(0,1), (0,2), (0,3), (1,4), (1,5)])
    # These exhaust the subcubic hub trees: zero, one or two degree-3 hubs
    # in the hub tree itself, with two possible only at h=6.
    for edges in hubs:
        E, w = list(edges), h
        for v in range(h):
            for _ in range(3-sum(v in e for e in edges)):
                E.append((v,w))
                w += 1
        assert w == 2*h+2
        yield tuple(sorted(tuple(sorted(e)) for e in E))

def representatives(h, cores):
    reps = {}
    counts = []
    for ci, E in enumerate(cores):
        g = [[] for _ in range(len(E)+1)]
        for i, (v,w) in enumerate(E):
            g[v].append((w,i))
            g[w].append((v,i))
        before = len(reps)
        for I in combinations(range(len(E)), 3):
            def enc(v, parent):
                return tuple(sorted((i in I, enc(w,v)) for w,i in g[v] if w != parent))
            # Suppressing all degree-2 vertices recovers this edge-marked core.
            key = min(enc(v,-1) for v in range(h))
            reps.setdefault(key, (ci,I))
        counts.append(len(reps)-before)
    return reps, counts

def expanded_ids(reps, L):
    children = []
    @cache
    def intern(branches):
        children.append(branches)
        return len(children)-1
    @cache
    def expand(key):
        branches = []
        for long, sub in key:
            v = expand(sub)
            for _ in range(L-1+long):
                v = intern((v,))
            branches.append(v)
        return intern(tuple(sorted(branches)))
    roots = [expand(key) for key in reps]
    assert len(set(roots)) == len(reps)
    return children, roots

def evaluate(children, W, modulus):
    # A[k] sums partial forests with an open root component of size k.
    # A child contributes F_child if detached, or A_child[j] z^j if attached.
    cap = len(W)-1
    rows, totals = [], []
    for branches in children:
        if not branches:
            A = [0,1]
        elif len(branches) == 1:
            b, = branches
            A = [0,totals[b]] + rows[b][1:cap]
        else:
            acc = [1]
            for b in branches:
                f = [totals[b]] + rows[b][1:]
                c = [0]*min(cap, len(acc)+len(f)-1)
                for i,x in enumerate(acc):
                    for j in range(min(len(f),len(c)-i)):
                        c[i+j] += x*f[j]
                acc = [x % modulus for x in c]
            A = [0]+acc
        rows.append(A)
        totals.append(sum(a*w for a,w in zip(A,W)) % modulus)
    return totals

P = 2**127-1
p, K = 101, 72
M = p**K
for h in (4,5,6):
    cores = list(core_list(h))
    reps, counts = representatives(h, cores)
    params = list(reps.values())
    print("h, raw choices, orbit counts by core:", h,
          len(cores)*comb(2*h+1,3), counts, flush=True)
    for L in (3,5,7):
        n = (2*h+1)*L+4
        children, roots = expanded_ids(reps,L)
        W = [0]+[(-1)**(k-1)*pow(1-2**k,-1,P) % P for k in range(1,n+1)]
        vals = evaluate(children,W,P)
        residues = [vals[v] for v in roots]
        prod = 1
        for i,r in enumerate(residues):
            for s in residues[:i]:
                prod = prod*(r-s) % P
        print("h,L,n,trees,distinct F(2),squared difference product mod P:",
              h,L,n,len(roots),len(set(residues)),prod*prod % P,flush=True)
        if prod == 0:
            for i,r in enumerate(residues):
                for j in range(i):
                    if r == residues[j]:
                        print("STABLE TIE",r,[(cores[ci],I) for ci,I in (params[j],params[i])],
                              flush=True)

        # At q=1+p, the normalized (-p)^n F has component weights
        # p^(k-1)/[k]_(1+p); k>K contributes zero modulo p^K.
        W = [0]+[p**(k-1)*pow(((1+p)**k-1)//p,-1,M) % M
                 for k in range(1,min(n,K)+1)]
        vals = evaluate(children,W,M)
        local = [vals[v] for v in roots]
        profile, previous, lastpair = [], 1, None
        for d in range(K):
            seen, pair = {}, None
            m = p**(d+1)
            for i,r in enumerate(local):
                x = r % m
                if x in seen:
                    pair = (seen[x],i)
                else:
                    seen[x] = i
            if len(seen) != previous:
                profile.append((d,len(seen)))
                previous = len(seen)
            if pair is None:
                break
            lastpair = pair
        print("101-adic (digit, cumulative classes):",profile,flush=True)
        if lastpair:
            print("last tied pair (core, long edge indices, stable residue):",
                  [(params[i][0],params[i][1],residues[i]) for i in lastpair],flush=True)
```
