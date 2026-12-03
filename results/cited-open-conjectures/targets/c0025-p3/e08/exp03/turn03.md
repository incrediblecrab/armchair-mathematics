```python
from pathlib import Path
from collections import Counter
from itertools import product
from fractions import Fraction
import random
import numpy as np

work = Path("ru_suz_rank3_zggx5sdy")
rng = random.Random(40601782)
dt = np.int16

def set_orbit(seed, gens, cap):
    first = np.sort(np.asarray(seed, dtype=dt)).tobytes()
    keys = [first]
    idx = {first: 0}
    out = [[] for _ in gens]
    for key in keys:
        S = np.frombuffer(key, dtype=dt)
        for i, g in enumerate(gens):
            w = np.sort(g[S]).tobytes()
            if w not in idx:
                if len(keys) >= cap:
                    raise ValueError(("set orbit exceeds", cap))
                idx[w] = len(keys)
                keys.append(w)
            out[i].append(idx[w])
    return np.array(out, dtype=dt), keys

def orbit_lengths(gens):
    left = set(range(len(gens[0])))
    ans = []
    while left:
        q = [left.pop()]
        for x in q:
            for g in gens:
                y = int(g[x])
                if y in left:
                    left.remove(y)
                    q.append(y)
        ans.append(len(q))
    return sorted(ans)

def inverse(p):
    q = np.empty_like(p)
    q[p] = np.arange(len(p), dtype=dt)
    return q

def transversal(gens, base):
    n = len(gens[0])
    ident = np.arange(n, dtype=dt)
    pts = [base]
    rows = [ident]
    loc = np.full(n, -1, dtype=np.int32)
    loc[base] = 0
    for i, x in enumerate(pts):
        for g in gens:
            y = int(g[x])
            if loc[y] < 0:
                loc[y] = len(pts)
                pts.append(y)
                rows.append(g[rows[i]])
    return np.array(pts), np.stack(rows), loc

def schreier_sample(gens, pts, T, loc):
    inv = np.empty_like(T)
    ident = np.arange(T.shape[1], dtype=dt)
    for i, t in enumerate(T):
        inv[i, t] = ident
    ans = []
    for _ in range(250):
        i = rng.randrange(len(T))
        g = rng.choice(gens)
        s = inv[loc[g[pts[i]]]][g[T[i]]]
        if np.any(s != ident):
            ans.append(s)
            if len(ans) == 16:
                break
    return ans

def chain(gens, target):
    if target == 1:
        return []
    if not gens:
        return None
    ident = np.arange(len(gens[0]), dtype=dt)
    moved = np.flatnonzero(gens[0] != ident)
    if not len(moved):
        return None
    b = int(moved[0])
    pts, T, loc = transversal(gens, b)
    if target % len(T):
        raise ValueError(("orbit does not divide known stabilizer order", target, len(T)))
    if len(T) == target:
        return [T]
    for _ in range(3):
        sub = chain(schreier_sample(gens, pts, T, loc), target // len(T))
        if sub is not None:
            return [T] + sub
    return None

def stabilizer_chain(gens, base, expected_index, expected_order):
    pts, T, loc = transversal(gens, base)
    assert len(pts) == expected_index
    for _ in range(8):
        ch = chain(schreier_sample(gens, pts, T, loc), expected_order)
        if ch is not None:
            import math
            assert math.prod(len(t) for t in ch) == expected_order
            return ch
    raise RuntimeError("Schreier samples did not generate the full stabilizer")

def fixed_hist(ch):
    # Write h=A*t*B with t in the largest transversal. Its fixed count
    # equals that of t*B*A, hence the number of letters where t=(B*A)^-1.
    j = max(range(len(ch)), key=lambda j: len(ch[j]))
    T = ch[j]
    others = ch[j+1:] + ch[:j]
    ident = np.arange(T.shape[1], dtype=dt)
    hist = Counter()
    for rows in product(*others):
        v = ident
        for r in rows:
            v = v[r]
        freq = np.bincount(1 + np.count_nonzero(T == inverse(v), axis=1))
        hist.update({int(i): int(freq[i]) for i in np.flatnonzero(freq)})
    return hist

for name, H, nsmall in (("Ru",35942400,2304), ("Suz",251596800,416)):
    P = np.load(work / (name+"_H.npy"))
    with np.load(work / (name+"_sub.npz")) as data:
        K, lab = data["gens"], data["labels"]
    counts = np.bincount(lab)
    seedsize = 975 if name == "Ru" else 525
    seed = np.flatnonzero(lab == np.flatnonzero(counts == seedsize)[0])
    S, keys = set_orbit(seed, P, nsmall)
    assert S.shape[1] == nsmall
    if name == "Suz":
        lines = np.load(work / "Suz_lines.npy")
        lookup = {tuple(row): i for i, row in enumerate(lines)}
        Kdual = [[lookup[tuple(row)] for row in np.sort(g[lines], axis=1)] for g in K]
        opts = [orbit_lengths(K), orbit_lengths(Kdual)]
        print(name, "J2 orbits on the two parabolics:", opts, flush=True)
        ok = [315 in {sum(s) for r in range(len(o)+1)
                       for s in __import__("itertools").combinations(o,r)} for o in opts]
        # An adjacent vertex of the Suzuki graph has 416-1-100=315
        # neighbors in the second subconstituent.
        assert ok.count(True) == 1
        L = P if ok[0] else np.load(work/"Suz_dual.npy")
    else:
        L = P
    m = L.shape[1]
    gens = np.concatenate((L, S+m), axis=1)
    np.save(work/(name+"_H_both.npy"), gens)
    n = 1+m+nsmall
    N = n*H
    print(name, "degree", n, "subdegrees", (1,m,nsmall), flush=True)

    incidence = Counter()
    for b, length in ((0,m),(m,nsmall)):
        ch = stabilizer_chain(list(gens), b, length, H//length)
        hist = fixed_hist(ch)
        assert sum(hist.values()) == H//length and hist[n] == 1
        print(name, "two-point stabilizer", H//length, "chain indices",
              [len(t) for t in ch], "fixed histogram", sorted(hist.items()), flush=True)
        for f, cnt in hist.items():
            assert f >= 2
            incidence[f] += length*cnt

    # For h in H with f fixed letters, the other fixed letters mark h
    # exactly f-1 times. In G, marking one fixed letter marks it f times.
    hhist = {}
    for f, a in incidence.items():
        assert a % (f-1) == 0
        hhist[f] = a//(f-1)
    hhist[1] = H-sum(hhist.values())
    ghist = {}
    for f, a in hhist.items():
        assert a >= 0 and n*a % f == 0
        ghist[f] = n*a//f
    D = ghist[0] = N-sum(ghist.values())
    moments = [sum(a*f**k for f,a in ghist.items()) for k in (0,1,2)]
    assert moments == [N,N,3*N]
    print(name, "ambient fixed-letter histogram:", sorted(ghist.items()))
    print("RESULT", name, "moments", moments, "D", D, "delta", Fraction(D,N),
          "325D-89N",325*D-89*N, flush=True)
```
