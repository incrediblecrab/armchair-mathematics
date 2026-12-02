```python
import os, tempfile
from math import comb
import numpy as np

def points(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()
        mask ^= b

def orbit_catalogue():
    # A marked hyperplane splits a point set into H in F_2^4 \ {0}
    # and A in an affine copy of F_2^4. Its stabilizer acts as
    # (H,A) -> (gH,gA+t), with g in GL(4,2).
    rows = [(0,)]
    for _ in range(4):
        rows = [r + tuple(v ^ b for v in r)
                for r in rows for b in range(1, 16) if b not in r]
    p = np.array(rows, dtype=np.uint8)
    assert p.shape == (20160, 16)
    rowid = {r.tobytes(): i for i, r in enumerate(p)}
    inv = np.array([rowid[r.tobytes()]
                    for r in p.argsort(axis=1).astype(np.uint8)], dtype=np.int32)

    def nibble_tables(perms):
        tab = np.zeros((len(perms), 4, 16), dtype=np.uint16)
        for j in range(4):
            for m in range(1, 16):
                b = m & -m
                tab[:, j, m] = (tab[:, j, m ^ b] |
                    (np.uint16(1) << perms[:, 4*j + b.bit_length()-1].astype(np.uint16)))
        return tab

    gl = nibble_tables(p)

    def images(tab, m):
        return (tab[:, 0, m & 15] | tab[:, 1, (m >> 4) & 15] |
                tab[:, 2, (m >> 8) & 15] | tab[:, 3, m >> 12])

    trans = nibble_tables(np.array([[v ^ t for v in range(16)]
                                     for t in range(16)], dtype=np.uint8))
    masks = np.arange(65536, dtype=np.uint32)
    tmin = np.bitwise_or.reduce(
        [trans[:, j, (masks >> (4*j)) & 15] for j in range(4)]).min(axis=0)
    treps, tsize = np.unique(tmin, return_counts=True)
    tsize_at = dict(zip(map(int, treps), map(int, tsize)))
    htype = np.full(65536, -1, dtype=np.int32)
    transporter = np.zeros(65536, dtype=np.int32)
    affine_keys, marked_sizes = [], []

    for h in range(0, 65536, 2):
        if htype[h] >= 0:
            continue
        him = images(gl, h)
        hu, first = np.unique(him, return_index=True)
        typ = len(affine_keys)
        htype[hu] = typ
        transporter[hu] = inv[first]
        stab = gl[him == h]
        assert len(hu) * len(stab) == 20160
        ac = np.full(65536, -1, dtype=np.int32)
        ms = np.zeros(65536, dtype=np.int32)
        for aa in treps:
            a = int(aa)
            if ac[a] >= 0:
                continue
            au = np.unique(tmin[images(stab, a)])
            assert (ac[au] == -1).all()
            ac[au] = a
            ms[a] = 31 * len(hu) * len(au) * tsize_at[a]
        affine_keys.append(ac[tmin].astype(np.uint16))
        marked_sizes.append(ms)
    ac = np.stack(affine_keys)
    ms = np.stack(marked_sizes)
    assert (htype[::2] >= 0).all()

    # Each table entry packs H in its low 16 bits and A in its high 16.
    split = np.zeros((4, 256, 31), dtype=np.uint32)
    for f in range(1, 32):
        pivot = f.bit_length()-1
        for j in range(4):
            for m in range(1, 256):
                b = m & -m
                v = 8*j + b.bit_length()
                val = 0
                if v <= 31:
                    u = (v & ((1 << pivot)-1)) | ((v >> (pivot+1)) << pivot)
                    val = 1 << (u + 16*((f & v).bit_count() % 2))
                split[j, m, f-1] = int(split[j, m ^ b, f-1]) | val

    def classify(raw):
        keys, sizes = [], []
        for off in range(0, len(raw), 1024):
            s = raw[off:off+1024]
            v = np.bitwise_or.reduce([split[j, (s >> (8*j)) & 255]
                                      for j in range(4)])
            h, a = v & 65535, v >> 16
            typ, g = htype[h], transporter[h]
            assert (typ >= 0).all()
            moved = np.bitwise_or.reduce([gl[g, j, (a >> (4*j)) & 15]
                                          for j in range(4)])
            key = (typ << 16) | ac[typ, moved].astype(np.int32)
            best = key.min(axis=1)
            k = (key == best[:, None]).sum(axis=1)
            marked = ms[best >> 16, best & 65535]
            assert (marked % k == 0).all()
            keys.append(best)
            sizes.append(marked // k)
        return np.concatenate(keys), np.concatenate(sizes)

    full = (1 << 31)-1
    reps = {31: np.array([full], dtype=np.uint32)}
    masses = {31: np.array([1], dtype=np.int64)}
    deletion = {}
    for n in range(31, 0, -1):
        children = np.array([int(m) ^ (1 << (v-1))
                             for m in reps[n] for v in points(int(m))],
                            dtype=np.uint32)
        raw, to_raw = np.unique(children, return_inverse=True)
        keys, sizes = classify(raw)
        _, first, ids = np.unique(keys, return_index=True, return_inverse=True)
        reps[n-1] = raw[first]
        masses[n-1] = sizes[first]
        assert np.array_equal(sizes, masses[n-1][ids])
        assert int(masses[n-1].sum()) == comb(31, n-1), n-1
        deletion[n] = ids[to_raw].reshape(-1, n).astype(np.int32)

    out = tempfile.mkdtemp(prefix="pg42-", dir=".")
    path = os.path.join(out, "catalogue.npz")
    np.savez_compressed(path, **{f"R{n}": a for n,a in reps.items()},
                        **{f"W{n}": a for n,a in masses.items()},
                        **{f"D{n}": a for n,a in deletion.items()})
    print("catalogue", path)
    print("GL(5,2) orbit counts, n=0..31:", [len(reps[n]) for n in range(32)])
    print("verified orbit-size sums at all 32 levels; total:",
          sum(int(w.sum()) for w in masses.values()))

orbit_catalogue()
```
