```python
from functools import cache
from pathlib import Path
import hashlib
import tempfile
import numpy as np
import scipy
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

out = Path(tempfile.mkdtemp(prefix="kalai-three-stars-"))
print("artifacts", out, "numpy", np.__version__, "scipy", scipy.__version__, flush=True)

n = 15
chords = [(i, j) for i in range(n) for j in range(i + 2, n)
          if (i, j) != (0, n - 1)]
bit = {e: 1 << k for k, e in enumerate(chords)}
a, b, c = (bit[e] for e in [(1, 14), (0, 2), (5, 7)])

@cache
def triang(i, j):
    if j - i <= 2:
        return (0,)
    ans = []
    for k in range(i + 1, j):
        sides = bit.get((i, k), 0) | bit.get((k, j), 0)
        right = triang(k, j)
        for t in triang(i, k):
            u = t | sides
            ans.extend(u | v for v in right)
    return tuple(ans)

T = triang(0, n - 1)
triang.cache_clear()
assert len(set(T)) == len(T) == 742900
assert all(t.bit_count() == 12 for t in T)

def star(e):
    return np.fromiter((i for i, t in enumerate(T) if t & e), np.int32)

A, B, C = map(star, (a, b, c))
assert len(A) == len(B) == len(C) == 208012
assert not np.intersect1d(A, B).size

def halves(seq):
    low = (1 << 64) - 1
    return (np.fromiter((x & low for x in seq), np.uint64, count=len(seq)),
            np.fromiter((x >> 64 for x in seq), np.uint64, count=len(seq)))

def masks(ids):
    return [T[i] for i in ids]

def pack(v):
    return int.from_bytes(np.packbits(v, bitorder="little").tobytes(), "little")

def unpack_ids(w, size):
    buf = np.frombuffer(w.to_bytes((size + 7) // 8, "little"), dtype=np.uint8)
    return np.flatnonzero(np.unpackbits(buf, bitorder="little", count=size))

def exact_match(L, R, seed, label):
    size = len(L)
    assert size == len(R) and size > 0
    ll, lh = halves(L)
    rl, rh = halves(R)
    ml = np.full(size, -1, np.int32)
    mr = ml.copy()

    # Small dense blocks give a starting matching, not a Hall certificate.
    rng = np.random.default_rng(seed)
    p, q = rng.permutation(size), rng.permutation(size)
    for s in range(0, size, 384):
        x, y = p[s:s+384], q[s:s+384]
        edges = ((ll[x, None] & rl[y]) | (lh[x, None] & rh[y])) == 0
        h = maximum_bipartite_matching(csr_matrix(edges), perm_type="column")
        ok = h >= 0
        ml[x[ok]] = y[h[ok]]
        mr[y[h[ok]]] = x[ok]
    print(label, "unmatched after blocks", int((ml < 0).sum()), flush=True)

    def verify():
        x = np.flatnonzero(ml >= 0)
        y = ml[x]
        assert np.array_equal(mr[y], x) and (mr >= 0).sum() == len(x)
        assert not np.any((ll[x] & rl[y]) | (lh[x] & rh[y]))

    if np.all(ml >= 0):
        verify()
        return ml, None, None

    # bad[k] indexes EVERY right vertex containing chord k.
    bad = [pack(((rl if k < 64 else rh) & np.uint64(1 << (k % 64))) != 0)
           for k in range(len(chords))]
    full = (1 << size) - 1

    def conflicts(i):
        w, res = L[i], 0
        while w:
            t = w & -w
            res |= bad[t.bit_length() - 1]
            w ^= t
        return res

    while np.any(ml < 0):
        roots = np.flatnonzero(ml < 0)
        free = pack(mr < 0)
        front, reached = roots, (ml < 0)
        unseen, layers = full, []
        while True:
            missed = unseen
            for i in front:
                missed &= conflicts(i)
                if not missed:
                    break
            nxt = unseen ^ missed
            if not nxt:
                z = np.flatnonzero(reached)
                neighbors = unpack_ids(full ^ unseen, size)
                # Recompute the exact union of neighborhoods directly from Z.
                nonneighbors = full
                for i in z:
                    nonneighbors &= conflicts(i)
                assert nonneighbors == unseen
                assert len(z) - len(neighbors) == len(roots)
                verify()
                print(label, "maximum matching", size - len(roots),
                      "Hall |Z|, |N|", len(z), len(neighbors), flush=True)
                return ml, z, neighbors
            if nxt & free:
                layers.append(nxt & free)
                break
            layers.append(nxt)
            front = mr[unpack_ids(nxt, size)]
            assert np.all(front >= 0)
            reached[front] = True
            unseen = missed

        last = len(layers) - 1

        def augment(i, d):
            allowed = full ^ conflicts(i)
            while layers[d] and (d == last or layers[d + 1]):
                opts = layers[d] & allowed
                if not opts:
                    break
                t = opts & -opts
                j = t.bit_length() - 1
                layers[d] ^= t
                if d == last or augment(mr[j], d + 1):
                    ml[i], mr[j] = j, i
                    return True
            return False

        gain = 0
        for i in roots:
            if not all(layers):
                break
            gain += augment(i, 0)
        assert gain > 0
        print(label, "augmenting path length", 2 * last + 1,
              "gain", gain, "remaining", len(roots) - gain, flush=True)

    verify()
    return ml, None, None

def run():
    ac = np.intersect1d(A, C)
    left = np.setdiff1d(C, ac)
    right = np.setdiff1d(A, ac)
    print("A intersection C", len(ac), "first matching order", len(left), flush=True)
    m, z, nb = exact_match(masks(left), masks(right), 67001, "C-to-A")
    if z is not None:
        Z, N = left[z], right[nb]
        family = np.union1d(Z, np.setdiff1d(A, N))
        assert len(family) == len(A) + len(Z) - len(N) > len(A)
        assert all(T[i] & c and not T[i] & a for i in Z)
        # Members of A intersection C cannot be neighbors because of c.
        np.savez_compressed(out / "counterexample.npz", Z=Z, N=N, family=family,
                            chords=np.array(chords))
        print("COUNTEREXAMPLE size", len(family),
              "family ID sha256", hashlib.sha256(family.astype("<i4").tobytes()).hexdigest())
        return

    ca = A.copy()
    ca[np.searchsorted(A, right[m])] = left
    assert np.array_equal(np.sort(ca), C)
    assert all(x == y or not (T[x] & T[y]) for x, y in zip(A, ca))
    occupied = np.fromiter((bool(T[i] & b) for i in ca), bool, count=len(ca))
    y = np.flatnonzero(~occupied)
    x = np.setdiff1d(B, C)
    assert len(x) == len(y)
    np.savez_compressed(out / "stage1.npz", A=A, C_of_A=ca, B=B)
    print("first matching PERFECT; B already present", int(occupied.sum()),
          "second matching order", len(x), flush=True)

    bins = [T[A[j]] | T[ca[j]] for j in y]
    m, z, nb = exact_match(masks(x), bins, 67002, "B-to-bins")
    if z is not None:
        np.savez_compressed(out / "stage2-deficit.npz", B_rows=x, bin_rows=y,
                            match=m, Z=x[z], N_bin_rows=y[nb])
        print("SECOND-STAGE DEFICIT ONLY", len(z) - len(nb),
              "unmatched bin owners", A[y[np.setdiff1d(np.arange(len(y)), m[m >= 0])]][:24].tolist())
        return

    ba = ca.copy()
    ba[y[m]] = x
    assert np.array_equal(np.sort(ba), B)
    counts = {2: 0, 3: 0}
    for i, j, k in zip(A, ba, ca):
        ids = {i, j, k}
        assert (T[i] | T[j] | T[k]).bit_count() == 12 * len(ids)
        counts[len(ids)] += 1
    table = np.column_stack((A, ba, ca)).astype("<i4")
    assert len(np.unique(table)) == sum(k * v for k, v in counts.items())
    np.savez_compressed(out / "partition.npz", bins_ABC=table, chords=np.array(chords))
    print("VERIFIED PARTITION", len(table), "bin size histogram", counts,
          "distinct triangulations", len(np.unique(table)),
          "table sha256", hashlib.sha256(table.tobytes()).hexdigest())

run()
```
