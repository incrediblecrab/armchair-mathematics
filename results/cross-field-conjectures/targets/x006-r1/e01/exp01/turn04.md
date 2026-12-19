```python
from collections import Counter
from functools import lru_cache
from math import prod
from time import monotonic
import base64
import zlib
import numpy as np

start = monotonic()

def encode(triples):
    raw = np.asarray(triples, dtype="<u2").tobytes()
    return base64.b85encode(zlib.compress(raw, 9)).decode("ascii")

def run(m):
    N = 1 << m
    full = N - 1
    L = 3**m
    U = (1 << L) - 1
    p = np.arange(N)[:, None]
    h = np.arange(N)[None, :]
    B = np.zeros((N, N), np.int16)
    C = B.copy()
    loss = np.full_like(B, -100)
    for j in range(m):
        own = (h >> j) & 1
        adv = ((p >> j) & 1) != own
        B += adv * (1 + own)
        C += (~adv) * (1 + own)
        loss = np.maximum(loss, 3*(B-3)-C)
    loss2 = np.maximum(loss, 3*(B-2)-C)
    fair, tight = loss <= 0, loss2 <= 0
    strength = fair.astype(np.uint8) + tight.astype(np.uint8)
    ids = np.arange(L, dtype=np.int32)
    H = [sum((((ids // 3**j) % 3 == i).astype(np.int32) << j)
             for j in range(m)) for i in range(3)]

    def packed(x):
        return int.from_bytes(np.packbits(x, bitorder="little").tobytes(), "little")

    mag = np.arange(1, 4, dtype=np.int8)[:, None]
    @lru_cache(800)
    def prefix(j, p, h):
        if not j:
            return np.array([0], np.int8), np.array([0], np.int8), np.array([True])
        pos, own = p >> (j-1), h >> (j-1)
        low = (1 << (j-1))-1
        d, r, f = prefix(j-1, p&low, h&low)
        v = mag if pos else -mag
        dn = d + (1-3*own)*v
        rn = np.maximum(r, (1-2*own)*v)
        return dn.ravel(), rn.ravel(), (f & (dn <= 3*rn)).ravel()

    @lru_cache(12000)
    def exact(p, h):
        if tight[p,h]:
            return U, U
        d, r, f = prefix(m, p, h)
        ff = U if fair[p,h] else packed(f)
        tt = packed(f & (d <= 2*r))
        assert (tt == U) == bool(tight[p,h])
        return ff, tt

    if m == 8:
        rem = [(24,216,216), (88,152,216)]
    else:
        # Use turn 3's exact residual counts to avoid recomputing strata
        # already settled there. Recover every residual triple, not a sample.
        quota = {(2,2):21, (3,2):98, (4,2):83, (4,3):5,
                 (5,2):33, (6,2):90, (7,2):20}
        F = [[packed(row[H[i]]) for row in fair] for i in range(3)]
        T = [[packed(row[H[i]]) for row in tight] for i in range(3)]
        order = np.argsort(H[0], kind="stable")
        starts = np.searchsorted(H[0][order], np.arange(N))
        V1,V2 = (strength[:,H[i][order]] for i in (1,2))
        @lru_cache(12000)
        def partners(b,c):
            s = np.maximum.reduceat(V1[b]+V2[c], starts)
            return np.flatnonzero(s == 4), np.flatnonzero(s == 3)
        def oneflex(p,b,c):
            hs, ts = partners(b,c)
            candidates = np.concatenate((hs,ts))
            order = np.argsort(np.concatenate((loss[p,hs],loss2[p,ts])), kind="stable")
            covered = 0
            for k in order:
                covered |= exact(p,int(candidates[k]))[int(k >= len(hs))]
                if covered == U:
                    return True
            return False
        rem = []
        for a in range(N):
            for b in range(a,N):
                if (full ^ (a|b)).bit_count() < 2:
                    continue
                both, one = a & b, a ^ b
                pair = T[0][a] & T[1][b]
                either = (F[0][a]&T[1][b]) | (T[0][a]&F[1][b])
                for c in range(b,N):
                    typ = ((full^(a|b|c)).bit_count(), ((both&~c)|(one&c)).bit_count())
                    if not quota.get(typ) or (pair & F[2][c]) or (either & T[2][c]):
                        continue
                    if not any(oneflex(*v) for v in dict.fromkeys(((a,b,c),(b,a,c),(c,a,b)))):
                        rem.append((a,b,c))
                        quota[typ] -= 1
        assert len(rem) == 350 and not any(quota.values())
        partners.cache_clear()
        del V1,V2,F,T
    print("m",m,"input residual",len(rem),"packed u16le triples zlib/base85",encode(rem),
          "elapsed",round(monotonic()-start,1),flush=True)

    # For one history and one designated agent, take the Cartesian product
    # of its three row predicates: prefix-fair for the designated agent,
    # prefix-fair AND terminal D<=2R for each other agent. Every point
    # of this rectangle can extend that history for EVERY positive final q.
    I = [np.concatenate([H[i] + (N if i != relaxed else 0)
                         for relaxed in range(3)]) for i in range(3)]

    @lru_cache(24)
    def predicates(p):
        pairs = [exact(p,h) for h in range(N)]
        return tuple(v[0] for v in pairs) + tuple(v[1] for v in pairs)

    @lru_cache(220)
    def intersections(p, domain):
        return np.fromiter(((s & domain).bit_count() for s in predicates(p)),
                           dtype=np.int64, count=2*N)

    def verify(rows):
        P = tuple(predicates(p) for p in rows)
        nodes = leaves = maxdepth = 0
        def visit(box, depth):
            nonlocal nodes, leaves, maxdepth
            nodes += 1
            maxdepth = max(maxdepth, depth)
            if nodes > 500 or monotonic()-start > 276:
                return False
            sizes = [s.bit_count() for s in box]
            c = [intersections(p,s) for p,s in zip(rows,box)]
            volume = c[0][I[0]] * c[1][I[1]] * c[2][I[2]]
            k = int(volume.argmax())
            v = int(volume[k])
            if not v:
                return False
            if v == prod(sizes):
                leaves += 1
                return True
            cert = [P[i][I[i][k]] for i in range(3)]
            inside = [s & w for s,w in zip(box,cert)]
            assert prod(x.bit_count() for x in inside) == v
            # Remove the certified rectangle. The children partition the
            # complement by the FIRST coordinate outside the rectangle.
            cur = list(box)
            children = []
            for i in sorted(range(3),key=lambda j: -(inside[j].bit_count()*65536//sizes[j])):
                outside = cur[i] ^ inside[i]
                if outside:
                    child = cur.copy()
                    child[i] = outside
                    children.append(tuple(child))
                cur[i] = inside[i]
            assert v + sum(prod(x.bit_count() for x in child) for child in children) == prod(sizes)
            return all(visit(child,depth+1) for child in children)
        ok = visit((U,U,U),0)
        return ok,nodes,leaves,maxdepth

    left = []
    nodehist = Counter()
    deepest = mostnodes = totalnodes = 0
    for j,rows in enumerate(rem):
        if monotonic()-start > 274:
            left.extend(rem[j:])
            break
        ok,nodes,leaves,depth = verify(rows)
        if ok:
            nodehist[nodes] += 1
            deepest = max(deepest,depth)
            mostnodes = max(mostnodes,nodes)
            totalnodes += nodes
        else:
            left.append(rows)
    weight = lambda x: (1,3,6)[len(set(x))-1]
    print("m",m,"full magnitude-product certificates",len(rem)-len(left),
          "labeled",sum(map(weight,rem))-sum(map(weight,left)),
          "total certificate nodes",totalnodes,"max nodes/depth",mostnodes,deepest,
          "node histogram",sorted(nodehist.items()),
          "still unresolved canonical/labeled",len(left),sum(map(weight,left)),
          "remaining packed u16le triples zlib/base85",encode(left),
          "elapsed",round(monotonic()-start,1),flush=True)
    intersections.cache_clear()
    predicates.cache_clear()
    exact.cache_clear()
    prefix.cache_clear()

run(8)
run(9)
```
