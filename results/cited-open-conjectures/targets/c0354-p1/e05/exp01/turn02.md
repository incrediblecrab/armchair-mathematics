```python
from base64 import b85decode
from hashlib import sha256
from struct import iter_unpack, pack
from zlib import decompress
import numpy as np

def verify(n, target, encoded_tree):
    # The earliest bad partner dominates B to the left iff, for EVERY prefix i,
    # |A intersect [i]| + |B intersect [i]| < i + h(A,B).
    masks = np.arange(1 << n, dtype=np.int32)
    pref = np.zeros((len(masks), n + 1), dtype=np.int16)
    for i in range(1, n + 1):
        pref[:, i] = pref[:, i-1] + ((masks >> (i-1)) & 1)
    rank = pref[:, -1]
    t = np.arange(n + 1, dtype=np.int16)
    live = ((rank >= 2) & (rank <= n-3)
            & ((2*pref - t).max(axis=1) >= np.maximum(2, 2*rank - n + 3)))
    masks, pref, rank = masks[live], pref[live], rank[live]
    h = np.maximum(2, rank[:, None] + rank - n + 3)
    bad = np.ones(h.shape, dtype=bool)
    for i in range(n + 1):
        v = pref[:, i]
        bad &= (v[:, None] + v < i + h)
    del h
    assert np.array_equal(bad, bad.T) and not bad.diagonal().any()
    degree = bad.sum(axis=1)
    prod = np.array([(int(a) & 15).bit_count() >= 3 and
                     (int(a) >> (n-9)).bit_count() <= 3 for a in masks])
    assert prod.sum() == target-1 and not bad[np.ix_(prod, prod)].any()
    print("n", n, "independent prefix computation:", len(masks), "live masks,",
          int(degree.sum())//2, "conflict edges", flush=True)

    def graph(order):
        packed = np.packbits(bad[np.ix_(order, order)], axis=1, bitorder="little")
        return [int.from_bytes(row.tobytes(), "little") for row in packed]

    def cover(P, adj):
        parts = []
        while P:
            Q, C = P, 0
            while Q:
                b = Q & -Q
                P ^= b
                C |= b
                Q &= adj[b.bit_length()-1]
            parts.append(C)
        return parts

    def indices(P):
        while P:
            b = P & -P
            yield b.bit_length()-1
            P ^= b

    def check_cover(P, parts, adj, order):
        seen = 0
        digest = sha256()
        for C in parts:
            assert C and not seen & C
            seen |= C
            ids = sorted(int(masks[order[i]]) for i in indices(C))
            digest.update(pack("<" + "H"*(len(ids)+1), len(ids), *ids))
            for i in indices(C):
                assert (C ^ (1 << i)) & ~adj[i] == 0
        assert seen == P
        return digest.hexdigest()

    U = (1 << len(masks))-1
    order = np.lexsort((masks, degree))
    adj = graph(order)
    loc = {int(masks[j]): i for i, j in enumerate(order)}
    tree = [a for (a,) in iter_unpack("<H", decompress(b85decode(encoded_tree)))]
    print("preorder (0 = clique-cover leaf):", tree)
    it = iter(tree)
    def replay(P):
        a = next(it)
        if a == 0:
            parts = cover(P, adj)
            assert len(parts) < target
            print("  leaf: masks", P.bit_count(), "cliques", len(parts),
                  "partition sha256", check_cover(P, parts, adj, order))
        else:
            R = adj[loc[a]]
            D = sum(1 << i for i, r in enumerate(adj) if R & r == R)
            assert R and D and not R & D
            assert all((adj[i] & R) == R for i in indices(D))
            print("  split: mask", a, "points", [i+1 for i in indices(a)],
                  "forbidden rectangle side counts", (P & R).bit_count(), (P & D).bit_count())
            replay(P & ~R)
            replay(P & ~D)
    replay(U)
    assert next(it, None) is None

    if n == 14:
        # Look for a one-leaf certificate expressible by a simple vertex order.
        # This does not restrict which families are considered.
        pd = bad[:, prod].sum(axis=1)
        for label, keys in [
            ("degree, -mask", (-masks, degree)),
            ("degree, product degree, mask", (masks, pd, degree)),
            ("degree, rank, mask", (masks, rank, degree)),
            ("product degree, degree, mask", (masks, degree, pd)),
            ("product degree, mask", (masks, pd)),
            ("degree + product degree, mask", (masks, degree+pd)),
            ("degree + 2*product degree, mask", (masks, degree+2*pd)),
            ("degree - product degree, mask", (masks, degree-pd)),
        ]:
            alt = np.lexsort(keys)
            alt_adj = graph(alt)
            parts = cover(U, alt_adj)
            print("  one-leaf ordering", label, ":", len(parts))
            if len(parts) < target:
                print("  verified whole-graph partition sha256",
                      check_cover(U, parts, alt_adj, alt))
                break

verify(13, 651, "c-muN00002009")
verify(14, 1301, "c-kvxWnfs#00ICA>j5e")
```
