```python
from itertools import combinations
from math import comb
from time import monotonic
import numpy as np

def katona(m, t):
    r = m - (m-t) % 2
    return (1 << (m-r)) * sum(comb(r, j) for j in range((r+t)//2, r+1))

def verify_expanded(n, p, q, witness):
    # Independent of path compatibility: count members inside every subset.
    full = (1 << n) - 1
    family = []
    for x in range(full+1):
        layer = witness.get(x.bit_count())
        if layer is not None and all((x & ((1 << m)-1)).bit_count() >= a for m, a in layer):
            family.append(x)
    def bad_rows(words, t):
        contained = np.zeros(1 << n, dtype=np.int64)
        contained[words] = 1
        for j in range(n):
            halves = contained.reshape(-1, 2, 1 << j)
            halves[:, 1, :] += halves[:, 0, :]
        bad = 0
        for x in words:
            if x.bit_count() < t:
                bad += 1
                continue
            bits = [1 << j for j in range(n) if x >> j & 1]
            # B meets x in <t places iff B is inside one of these masks.
            bad += any(contained[(full ^ x) | sum(E)] != 0
                       for E in combinations(bits, t-1))
        return bad
    return len(family), bad_rows(family, p), bad_rows([full ^ x for x in family], q)

def experiment(n, p, q, deadline):
    start = monotonic()
    ranks = list(range(p, n-q+1))
    R = len(ranks)
    P, split = max((katona(m,p)*katona(n-m,q), m) for m in ranks)
    u, v = split-(split-p)%2, n-split-(n-split-q)%2
    free = n-u-v
    product_counts = {}
    for k in ranks:
        w = sum(comb(u,a)*comb(v,b)*comb(free,k-a-b)
                for a in range((u+p)//2, u+1) for b in range((v-q)//2+1)
                if 0 <= k-a-b <= free)
        if w:
            product_counts[k] = w
    assert sum(product_counts.values()) == P

    def layer_weight(k, L):
        row = [1]+[0]*k
        for j in range(1,n+1):
            for h in range(min(k,j), L[j]-1, -1):
                if h:
                    row[h] += row[h-1]
            if L[j]:
                row[L[j]-1] = 0  # L increases by at most one.
        return row[k]

    labels, paths, weights, total = [], [], [], 0
    for k in ranks:
        # A peak at (m,a) has a ones and b=m-a zeros before the cut.
        # Two irredundant peaks have strictly increasing a's and b's.
        layers = []
        for h in (0,1,2):
            for aa in combinations(range(1,k+1), h):
                for bb in combinations(range(n-k), h):
                    peaks = tuple((a+b,a) for a,b in zip(aa,bb))
                    L = tuple(max([0,k+j-n]+[a-max(0,m-j) for m,a in peaks])
                              for j in range(n+1))
                    total += 1
                    if max(2*c-j for j,c in enumerate(L)) < max(p,2*k-n+q):
                        continue
                    layers.append((layer_weight(k,L),peaks,L))
        layers.sort(key=lambda t:(-t[0],t[1]))
        assert len({t[2] for t in layers}) == len(layers)
        weights.append([t[0] for t in layers]+[0])
        labels.append([t[1] for t in layers]+[None])
        paths.append([t[2] for t in layers])
    D0 = [(1 << len(w))-1 for w in weights]
    allr = tuple(range(R))
    tables = []
    for s,k in enumerate(ranks):
        tabs = [[0]*(n+2) for _ in range(n+1)]
        for i,L in enumerate(paths[s]):
            bit = 1 << i
            for j,c in enumerate(L):
                tabs[j][c] |= bit
        for row in tabs:
            for a in range(n-1,-1,-1):
                row[a] |= row[a+1]
        tables.append(tabs)

    adj = [[None]*R for _ in allr]
    for r,k in enumerate(ranks):
        for s,l in enumerate(ranks):
            if r == s:
                continue
            t = max(p,k+l-n+q)
            empty = 1 << len(paths[s])
            rows = []
            for peaks in labels[r][:-1]:
                z = empty
                # L_r+L_s-j has a maximum at a peak of L_r or an endpoint.
                # Neither endpoint can reach t.
                for m,a in peaks:
                    h = m-a+t
                    if h <= n:
                        z |= tables[s][m][h]
                rows.append(z)
            adj[r][s] = rows+[D0[s]]

    # Check that the product itself occurs with the computed DP weights.
    prod_ids = []
    for r,k in enumerate(ranks):
        if k not in product_counts:
            prod_ids.append(len(paths[r]))
            continue
        L = tuple(max(0,k+j-n,(u+p)//2-max(0,u-j),
                      k-(v-q)//2-max(0,n-v-j)) for j in range(n+1))
        i = paths[r].index(L)
        assert weights[r][i] == product_counts[k]
        prod_ids.append(i)
    assert all(adj[r][s][prod_ids[r]] >> prod_ids[s] & 1
               for r,s in combinations(allr,2))
    print("INSTANCE", (n,p,q), "P", P, "product blocks/free", (u,v,free),
          "rank counts", product_counts, "distinct nonempty layers", total,
          "self-compatible", [len(t) for t in paths], flush=True)

    def first(x):
        return (x & -x).bit_length()-1

    best = P
    bestids = dict(enumerate(prod_ids))
    nodes = 0
    def save(score, ids):
        nonlocal best,bestids
        if score > best:
            witness = {ranks[r]:labels[r][i] for r,i in ids.items() if labels[r][i] is not None}
            cert = verify_expanded(n,p,q,witness)
            print("STRICT WIN", (n,p,q), score, "expanded size/bad rows intersection/union",
                  cert, "rank: (quotas, count)",
                  {ranks[r]:(labels[r][i],weights[r][i]) for r,i in ids.items()
                   if labels[r][i] is not None}, flush=True)
            assert cert == (score,0,0)
            best,bestids = score,dict(ids)

    # Delete a value if even its best compatible choice at *each* other
    # rank, ignoring all conflicts among those choices, cannot beat P.
    D = D0.copy()
    passes = 0
    while all(D):
        passes += 1
        changed = False
        for r in sorted(allr,key=lambda h:-weights[h][first(D[h])]):
            x = D[r]
            keep = 0
            others = [s for s in allr if s != r]
            for_s = [(D[s],weights[s],adj[r][s]) for s in others]
            while x:
                bit = x & -x
                x ^= bit
                i = bit.bit_length()-1
                ub = weights[r][i]
                for mask,w,rows in for_s:
                    z = mask & rows[i]
                    if not z:
                        break
                    ub += w[first(z)]
                else:
                    if ub > P:
                        keep |= bit
            changed |= keep != D[r]
            D[r] = keep
            if not keep:
                break
        if not changed:
            break
    print("root star-filter passes", passes, "survivors (empty choices included)",
          [x.bit_count() for x in D], flush=True)

    def dfs(rem, dom, score, chosen):
        nonlocal nodes
        nodes += 1
        if nodes % 512 == 0 and monotonic() >= deadline:
            raise TimeoutError
        top = {r:first(dom[r]) for r in rem}
        mx = {r:weights[r][top[r]] for r in rem}
        ub = score + sum(mx.values())
        if ub <= best:
            return

        # Exact two-rank bounds. Losses on disjoint rank pairs can be added.
        losses = []
        pressure = dict.fromkeys(rem,0)
        for r,s in combinations(rem,2):
            if (adj[r][s][top[r]] >> top[s]) & 1:
                continue
            a,b = (r,s) if dom[r].bit_count() <= dom[s].bit_count() else (s,r)
            x,dy = dom[a],dom[b]
            pair = -1
            while x:
                bit = x & -x
                x ^= bit
                i = bit.bit_length()-1
                wi = weights[a][i]
                if wi+mx[b] <= pair:
                    break
                y = dy & adj[a][b][i]
                if y:
                    pair = max(pair,wi+weights[b][first(y)])
            if pair < 0:
                return
            loss = mx[r]+mx[s]-pair
            if ub-loss <= best:
                return
            losses.append((loss,r,s))
            pressure[r] += loss+1
            pressure[s] += loss+1
        if not losses:
            save(ub,dict(chosen)|top)
            return
        used = 0
        for loss,r,s in sorted(losses,reverse=True):
            pairbits = (1 << r) | (1 << s)
            if not used & pairbits:
                ub -= loss
                used |= pairbits
        if ub <= best:
            return
        r = max(rem,key=lambda r:(pressure[r],mx[r],-dom[r].bit_count()))
        rest = tuple(s for s in rem if s != r)
        optimistic_rest = score+sum(mx[s] for s in rest)
        x = dom[r]
        seen = set()
        while x:
            bit = x & -x
            x ^= bit
            i = bit.bit_length()-1
            wi = weights[r][i]
            if wi+optimistic_rest <= best:
                break
            key = tuple(dom[s] & adj[r][s][i] for s in rest)
            if 0 in key or key in seen:
                continue
            seen.add(key)
            child = dict(zip(rest,key))
            if score+wi+sum(weights[s][first(child[s])] for s in rest) > best:
                dfs(rest,child,score+wi,chosen+[(r,i)])
    try:
        if all(D):
            dfs(allr,dict(enumerate(D)),0,[])
    except TimeoutError:
        print("INCOMPLETE", (n,p,q), "incumbent", best, "nodes", nodes, flush=True)
        return False
    print("EXACT", (n,p,q), "quota maximum", best, "product", P,
          "DFS nodes", nodes, "seconds", round(monotonic()-start,2), flush=True)
    return True

end = monotonic()+265
for case in [(17,2,2),(18,2,3),(19,2,2),(20,2,3),(19,2,4),(20,3,4),(21,2,2)]:
    if monotonic()+12 >= end or not experiment(*case,end):
        break
```
