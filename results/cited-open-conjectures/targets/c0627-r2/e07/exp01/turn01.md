```python
import itertools, math, pickle, tempfile, time
from collections import Counter
from pathlib import Path
import numpy as np

work = Path(tempfile.mkdtemp(prefix="egz11_"))
print("work:", work, flush=True)
start = time.monotonic()
powers = 3 ** np.arange(5)
b = (np.arange(243)[:, None] // powers % 3).astype(np.int16)
b = np.column_stack((b, (1 - b.sum(1)) % 3)).astype(np.int16)
basis = tuple(map(int, powers)) + (0,)
eye = np.eye(6, dtype=np.int16)
assert np.array_equal(b[list(basis)], eye)
identity = np.arange(243, dtype=np.uint8)

# Barycentric coordinates in the affine hyperplane sum(x)=1 in F_3^6.
# Exchange the j-th basis point for p, then normalize the new basis.
ex = np.zeros((6, 243, 243), dtype=np.uint8)
for j in range(6):
    for p in np.flatnonzero(b[:, j]):
        moved = (b + b[:, j, None] * b[p, j] * (eye[j] - b[p])) % 3
        ex[j, p] = moved[:, :5] @ powers
        assert ex[j, p, p] == basis[j]

reps = [()]
autos = [np.array([b[:, perm[:5]] @ powers
                   for perm in itertools.permutations(range(6))], dtype=np.uint8)]
tables = []
for d in range(1, 6):
    n = 6 + d
    ids = np.full((len(reps), 243), -1, dtype=np.int32)
    trans = np.empty((*ids.shape, 243), np.uint8) if d < 5 else None
    newreps, newautos = [], []
    mass = 0

    for h, prefix in enumerate(reps):
        for p in range(243):
            if ids[h, p] != -1:
                continue
            extra = prefix + (p,)
            points = basis + extra
            rid = len(newreps)
            newreps.append(extra)
            stab, generators = 0, []
            seen = set()

            # Populate every chart of this unmarked configuration: delete one
            # point, normalize its spanning parent, and use all parent automorphisms.
            for j, deleted in enumerate(points):
                if deleted in seen:
                    continue
                seen.add(deleted)
                if j < 6:
                    i = next((i for i, t in enumerate(extra) if b[t, j]), None)
                    if i is None:
                        continue
                    F = ex[j, extra[i]]
                else:
                    i = j - 6
                    F = identity
                parent = 0
                for l, t in enumerate(extra[:i] + extra[i+1:]):
                    oldids, oldtrans = tables[l]
                    key = (parent, F[t])
                    parent = int(oldids[key])
                    F = oldtrans[key][F]

                A = autos[parent]
                locations = A[:, F[deleted]]
                ids[parent, locations] = rid
                if d < 5:
                    loc, sel = np.unique(locations, return_index=True)
                    maps = A[sel][:, F]
                    inv = np.empty_like(maps)
                    np.put_along_axis(inv, maps.astype(np.intp),
                                      np.broadcast_to(identity, maps.shape), axis=1)
                    trans[parent, loc] = inv
                if parent == h:
                    fixing = np.flatnonzero(locations == p)
                    stab += len(fixing)
                    if len(fixing) and d < 5:
                        generators.append(A[fixing][:, F])

            assert stab and ids[h, p] == rid
            if d < 5:
                newautos.append(np.concatenate(generators))
            perm_stab = stab * math.prod(math.factorial(k) for k in Counter(points).values())
            size, rem = divmod(math.factorial(n), perm_stab)
            assert rem == 0
            mass += size

    # Independent completeness check: all d-spaces in the tagged sum-zero hyperplane.
    expected = (math.prod(3**(n-1-i)-1 for i in range(d)) //
                math.prod(3**(d-i)-1 for i in range(d)))
    assert np.all(ids >= 0) and mass == expected, (n, mass, expected)
    print("n, raw extensions, classes, labeled mass, seconds:",
          n, ids.size, len(newreps), mass, round(time.monotonic()-start, 1), flush=True)
    if n in (9, 10):
        assert len(newreps) == {9:473, 10:5287}[n]
    if d < 5:
        tables.append((ids, trans))
    reps, autos = newreps, newautos
    if n == 10:
        with (work / "ten.pkl").open("wb") as f:
            pickle.dump((reps, autos, tables), f, protocol=5)

R = np.array(reps, dtype=np.uint8)
np.save(work / "eleven.npy", R)
Z = (np.arange(243)[:, None] // powers % 3).astype(np.int8)
digits = b.astype(np.int8)
misses = []
tally = np.zeros((3, 12), dtype=np.int64)
for start_i in range(0, len(R), 128):
    P = digits[R[start_i:start_i+128]]
    X = np.concatenate(((-Z @ P) % 3, np.broadcast_to(Z, (len(P), *Z.shape))), axis=2)
    lengths = X.sum(2)
    L = lengths == 15
    direct = np.column_stack((L.any(1), (L[:, :, None] & (X < 2)).any(1)))
    tally[0] += direct.sum(0)
    for i in np.flatnonzero(~direct.all(1)):
        three = X[i, lengths[i] == 3]
        pairs = (three[:, None] + three[None, :]).reshape(-1, 11)
        pairs = pairs[(pairs <= 2).all(1)]
        via_two = np.r_[len(pairs) > 0, (pairs < 2).any(0)]
        tally[1] += ~direct[i] & via_two
        unresolved = ~direct[i] & ~via_two
        tally[2] += unresolved
        misses.extend((start_i + int(i), int(j)-1) for j in np.flatnonzero(unresolved))

np.save(work / "misses.npy", np.array(misses, dtype=np.int32).reshape(-1, 2))
print("patterns: unrestricted then single cap-one coordinate 0..10")
print("15-witness / two disjoint triples only / unresolved:", tally.tolist())
print("totals:", tally.sum(1).tolist(), "kernels with misses:", len(set(i for i,j in misses)))
print("first misses (extra point codes, marked coordinate; -1=unrestricted):",
      [(R[i].tolist(),j) for i,j in misses[:8]])
print("seconds:", round(time.monotonic()-start,1), flush=True)
```
