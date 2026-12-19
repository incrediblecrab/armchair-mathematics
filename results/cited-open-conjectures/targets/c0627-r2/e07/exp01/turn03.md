```python
import itertools, math, time
from collections import Counter, defaultdict
import numpy as np

start = time.monotonic()
powers = 3 ** np.arange(5)
V = (np.arange(243)[:, None] // powers % 3).astype(np.int16)
b = np.column_stack((V, (1 - V.sum(1)) % 3)).astype(np.int16)
basis = tuple(map(int, powers)) + (0,)
eye = np.eye(6, dtype=np.int16)
identity = np.arange(243, dtype=np.uint8)
assert np.array_equal(b[list(basis)], eye)

# Rebuild in memory; no files from previous runs are required.
ex = np.zeros((6, 243, 243), dtype=np.uint8)
for j in range(6):
    for p in np.flatnonzero(b[:, j]):
        moved = (b + b[:, j, None] * b[p, j] * (eye[j] - b[p])) % 3
        ex[j, p] = moved[:, :5] @ powers

reps = [()]
autos = [np.array([b[:, perm[:5]] @ powers
                   for perm in itertools.permutations(range(6))], dtype=np.uint8)]
tables = []
for d in range(1, 6):
    n = 6 + d
    ids = np.full((len(reps), 243), -1, dtype=np.int32)
    trans = np.empty((*ids.shape, 243), np.uint8) if d < 5 else None
    newreps, newautos, mass = [], [], 0
    for h, prefix in enumerate(reps):
        for p in range(243):
            if ids[h, p] != -1:
                continue
            extra = prefix + (p,)
            points = basis + extra
            rid = len(newreps)
            newreps.append(extra)
            stab, generators, seen = 0, [], set()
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
                    i, F = j - 6, identity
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
    expected = (math.prod(3**(n-1-i)-1 for i in range(d)) //
                math.prod(3**(d-i)-1 for i in range(d)))
    assert np.all(ids >= 0) and mass == expected
    if d < 5:
        tables.append((ids, trans))
    reps, autos = newreps, newautos

R = np.array(reps, dtype=np.uint8)
assert R.shape == (74855, 5) and mass == 1506472167928
Z = V.astype(np.int8)
digits = b.astype(np.int8)
cases = defaultdict(set)
screen = Counter()
for h in range(0, len(R), 128):
    P = digits[R[h:h+128]]
    X = np.concatenate(((-Z @ P) % 3, np.broadcast_to(Z, (len(P), *Z.shape))), axis=2)
    lengths = X.sum(2)
    L = lengths == 15
    direct = np.column_stack((L.any(1), (L[:, :, None] & (X < 2)).any(1)))
    screen["direct"] += int(direct.sum())
    for i in np.flatnonzero(~direct.all(1)):
        three = X[i, lengths[i] == 3]
        pairs = (three[:, None] + three[None, :]).reshape(-1, 11)
        pairs = pairs[(pairs <= 2).all(1)]
        via_two = np.r_[len(pairs) > 0, (pairs < 2).any(0)]
        screen["two"] += int((~direct[i] & via_two).sum())
        for s in np.flatnonzero(~direct[i] & ~via_two):
            screen["miss"] += 1
            if s:
                cases[h+int(i)].add((int(s)-1,)*3)
            else:
                cases[h+int(i)].update(t for t in itertools.combinations_with_replacement(range(11), 3)
                                       if t[0] != t[2])

assert (screen["direct"], screen["two"], screen["miss"]) == (896863, 1376, 21)
assert sum(map(len, cases.values())) == 295
print("screen:", dict(screen), "classes:", len(cases), flush=True)

directions = [a for a in V[1:] if a[np.flatnonzero(a)[0]] == 1]
H = np.column_stack((V, -V.sum(1) % 3)).astype(np.int16)
assert len(directions) == 121
hist, remaining, minima = Counter(), [], []
for i, triples in sorted(cases.items()):
    Q = V[R[i]]
    P0 = np.column_stack((Q, (1 - Q.sum(1)) % 9)).astype(np.int16)
    todo = {t: tuple((j, 8-d) for j,d in Counter(t).items()) for t in sorted(triples)}
    per_kernel = Counter()
    for number, a in enumerate(directions, 1):
        # For a true lift P0+3D and z=a+3v, the unknown head shift is
        # 3h with h=-aD, sum(h)=0 mod 3. Check all 243 shifts.
        z = a + 3*V
        head = ((-z @ P0)[None, :, :] + 3*H[:, None, :]) % 9
        plus = np.concatenate((head, np.broadcast_to(z, (243,243,5))), axis=2)
        X = np.concatenate((plus, (-plus) % 9), axis=1)
        lengths = X.sum(2)
        assert not np.any(lengths % 9)
        L = lengths == 45
        if not L.any(1).all():
            continue
        tests = {(j,c): X[:,:,j] <= c for j,c in set(jc for cond in todo.values() for jc in cond)}
        for t, cond in list(todo.items()):
            ok = L.copy()
            for jc in cond:
                ok &= tests[jc]
            least = int(ok.sum(1).min())
            if least:
                hist[number] += 1
                per_kernel[(int(a @ powers), least)] += 1
                minima.append(least)
                del todo[t]
        if not todo:
            break
    remaining.extend((R[i].tolist(), t) for t in todo)
    print("extra codes:", R[i].tolist(), "exact cases:", len(triples),
          "settled:", len(triples)-len(todo), "last direction number:", number,
          "(direction code, minimum witnesses), frequency:", sorted(per_kernel.items()), flush=True)

print("first covering direction histogram:", sorted(hist.items()))
print("certified / unresolved:", len(minima), len(remaining))
print("minimum feasible residues in a certified direction/shift:", min(minima, default=None))
print("unresolved (extra codes, deficit locations):", remaining)
print("seconds:", round(time.monotonic()-start,1), flush=True)
```
