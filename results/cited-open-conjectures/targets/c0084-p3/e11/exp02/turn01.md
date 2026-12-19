```python
from itertools import permutations, combinations
from collections import Counter
import numpy as np

def screen(n):
    perms = list(permutations(range(1, n + 1)))
    rank = {p: i for i, p in enumerate(perms)}
    m = 1 << n
    N = len(perms) * m
    ids = np.arange(N, dtype=np.int32)
    bits = np.arange(m, dtype=np.int32)
    signs = 1 - 2 * ((bits[:, None] >> np.arange(n)) & 1)
    A = (np.array(perms)[:, None, :] * signs).reshape(N, n).astype(np.int8)
    neg = (A < 0).sum(axis=1).astype(np.int16)
    even = (neg % 2 == 0)
    ld = np.zeros(N, dtype=np.int16)
    R = np.empty((N, n*n), dtype=np.int32)
    for i in range(n):
        R[:, i] = ids ^ (1 << i)
    sb = [0] * n
    sd = [0] * n
    for h, (i, j) in enumerate(combinations(range(n), 2)):
        ld += (A[:, i] > A[:, j]).astype(np.int16)
        ld += (-A[:, i] > A[:, j]).astype(np.int16)
        k = n + 2*h
        flip = (1 << i) | (1 << j)
        bit_swap = bits ^ ((((bits >> i) ^ (bits >> j)) & 1) * flip)
        swapped = []
        for p in perms:
            u = list(p)
            u[i], u[j] = u[j], u[i]
            swapped.append(rank[tuple(u)])
        R[:, k] = (m*np.array(swapped)[:, None] + bit_swap).ravel()
        R[:, k+1] = R[:, k] ^ flip
        if j == i+1:
            sb[j] = sd[j] = k
        if (i, j) == (0, 1):
            sd[0] = k+1
    lb = ld + neg
    def desc(g, length):
        return ((length[R[:, g]] < length[:, None]) @
                (1 << np.arange(n))).astype(np.int16)
    db, dd = desc(sb, lb), desc(sd, ld)

    # All products of subwords of one reduced word, independently in B and D.
    def ideal(w, gens, des, length):
        word = []
        u = int(w)
        while u:
            b = int(des[u])
            assert b
            s = gens[(b & -b).bit_length()-1]
            word.append(s)
            u = int(R[u, s])
        assert len(word) == length[w]
        I = np.zeros(N, dtype=bool)
        I[0] = True
        for s in reversed(word):
            I |= I[R[:, s]]
        return I

    if n == 5:
        tops = np.flatnonzero(even)
        assert len(tops) == 1920
    else:
        cs = set()
        for word in permutations(sd):
            c = 0
            for s in word:
                c = int(R[c, s])
            cs.add(c)
        tops = sorted(c ^ (m-1) for c in cs)  # left multiplication by -id
        assert len(tops) == 32 and all(ld[w] == 24 for w in tops)

    levels = [np.flatnonzero(even & (ld == k)) for k in range(n*(n-1)+1)]
    def window(v):
        return tuple(map(int, A[v]))

    stats = {g: Counter() for g in ("both_full_top_descents", "pairwise_intersections")}
    hist, causes, best = {}, {}, {}
    for w in tops:
        w = int(w)
        IB = ideal(w, sb, db, lb)
        ID = ideal(w, sd, dd, ld)
        assert not np.any(ID & (~IB | ~even))
        if n == 6:
            # Independent dual check: compute [c,w0] by D covers.
            c = w ^ (m-1)
            upper = np.zeros(N, dtype=bool)
            upper[c] = True
            for k in range(int(ld[c])+1, len(levels)):
                v = levels[k]
                u = R[v, n:]
                upper[v] = ((ld[u] == k-1) & upper[u]).any(axis=1)
            assert np.array_equal(ID, upper[ids ^ (m-1)])

        def defect(I, neighbors, top_length):
            q = np.full(N, -1, dtype=np.int16)
            q[I] = I[neighbors[I]].sum(axis=1) - top_length
            assert np.all(q[I] >= 0)
            return q
        qb = defect(IB, R, lb[w])
        qd = defect(ID, R[:, n:], ld[w])
        V = np.flatnonzero(ID)
        short_loss = IB[R[V, :n]].sum(axis=1)
        order_loss = (IB & ~ID)[R[V, n:]].sum(axis=1)
        assert np.array_equal(qd[V]-qb[V], neg[w]-short_loss-order_loss)

        full = ((db[V] & db[w]) == db[w]) & ((dd[V] & dd[w]) == dd[w])
        for group, st in stats.items():
            f = full if group == "both_full_top_descents" else np.ones(len(V), bool)
            st["tops"] += 1
            st["comparable_pairs"] += int(f.sum())
            st["B_zero"] += int((f & (qb[V] == 0)).sum())

        X = V[qb[V] == 0]
        jb = db[X] & db[w]
        E = R[X]
        hits = ((qb[E] > 0) & (lb[E] > lb[X, None]) &
                ((db[E] & jb[:, None]) == jb[:, None]))
        keep = hits[:, :n].any(axis=1) & ~hits[:, n:].any(axis=1)
        X = X[keep]
        if not len(X):
            continue

        # For each v, store an actual positive z >= v, or -1. No maximality
        # restriction on z. Also track witnesses positive in both systems.
        wit = np.where(qd > 0, ids, -1)
        common = (qd > 0) & (qb > 0)
        if np.any(qd[X] == 0):
            for k in range(int(ld[w])-1, -1, -1):
                v = levels[k][ID[levels[k]]]
                if not len(v):
                    continue
                u = R[v, n:]
                covers = ld[u] == k+1
                wit[v] = np.maximum(wit[v], np.where(covers, wit[u], -1).max(axis=1))
                common[v] |= (covers & common[u]).any(axis=1)

        for x in X:
            x = int(x)
            JB, JD = int(db[x] & db[w]), int(dd[x] & dd[w])
            bothfull = JB == db[w] and JD == dd[w]
            en = R[x, n:]
            elig = en[ID[en] & (ld[en] > ld[x]) & ((dd[en] & JD) == JD)]
            rescue = elig[qd[elig] > 0]
            iszero = qd[x] == 0
            if not iszero:
                category = "D_start_positive"
            elif wit[x] < 0:
                category = "D_zero_no_witness"
                assert not len(rescue)
            elif len(rescue):
                category = "D_zero_witness_rescued"
            else:
                category = "COUNTEREXAMPLE"

            for group, st in stats.items():
                if group == "both_full_top_descents" and not bothfull:
                    continue
                st["B_short_only_nonempty"] += 1
                st[category] += 1
                if iszero and wit[x] >= 0:
                    st["D_zero_with_witness_positive_in_both"] += int(common[x])
                    hist.setdefault(group, Counter())[len(rescue)] += 1
                    for y in rescue:
                        oldelig = (db[y] & JB) == JB
                        assert lb[y] > lb[x] and IB[y] and not (oldelig and qb[y] > 0)
                        cause = ("new_positive_only" if oldelig else
                                 "new_eligible_only" if qb[y] > 0 else "both_new")
                        causes.setdefault(group, Counter())[cause] += 1
                key = group, category
                score = (len(rescue), int(ld[w]), int(ld[x]), w, x)
                if key not in best or score < best[key][0]:
                    sh = R[x, :n]
                    sh = sh[(qb[sh] > 0) & (lb[sh] > lb[x]) & ((db[sh]&JB) == JB)]
                    def info(v):
                        return (window(v), int(lb[v]), int(ld[v]), int(qb[v]+lb[w]),
                                int(qd[v]+ld[w]))
                    z = int(wit[x])
                    if iszero and z >= 0:
                        assert ideal(z, sd, dd, ld)[x] and ID[z] and qd[z] > 0
                    sample = dict(w=window(w), x=info(x), top_lengths=(int(lb[w]), int(ld[w])),
                                  sizes=(int(IB.sum()), int(ID.sum())),
                                  JB=[j for j in range(n) if JB >> j & 1],
                                  JD=[j for j in range(n) if JD >> j & 1],
                                  neg_S_L=(int(neg[w]), int(IB[R[x,:n]].sum()),
                                           int((IB & ~ID)[R[x,n:]].sum())),
                                  B_detectors=[(window(y), int(qb[y]+lb[w])) for y in sh],
                                  D_eligible=[info(y) for y in elig],
                                  D_witness=info(z) if z >= 0 else None)
                    best[key] = (score, sample)
    print("RANK", n, "vertex data = (window, lengthB, lengthD, degreeB, degreeD)")
    for group, st in stats.items():
        print(group, dict(st), "rescue multiplicities", dict(hist.get(group, {})),
              "rescue edge causes", dict(causes.get(group, {})))
        for (g, cat), (_, sample) in best.items():
            if g == group:
                print(cat, sample)
    print(flush=True)

screen(5)
screen(6)
```
