```python
from collections import Counter
from functools import cache
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

n = 12
end = monotonic() + 257
chords = [(i, j) for i in range(n) for j in range(i+2, n)
          if (i, j) != (0, n-1)]
bit = {e: 1 << k for k, e in enumerate(chords)}
ear = bit[0, 2]
ears = sum(bit[e] for e in chords if e[1]-e[0] in (2, n-2))

def ids(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

@cache
def triang(i, j):
    if j <= i+1:
        return (0,)
    return tuple(a | b | bit.get((i, k), 0) | bit.get((k, j), 0)
                 for k in range(i+1, j)
                 for a in triang(i, k) for b in triang(k, j))

T = triang(0, n-1)
assert len(T) == len(set(T)) == 16796 and all(t.bit_count() == 9 for t in T)
freq = Counter(k for t in T for k in ids(t))
T = sorted(T, key=lambda t: (bool(t & ear), -sum(freq[k] for k in ids(t)), t))
m = sum(not t & ear for t in T)
s = len(T)-m
assert (m, s) == (11934, 4862)
O = (1 << m)-1
S = ((1 << s)-1) << m
ALL = O | S
pools = [sum(1 << i for i,t in enumerate(T) if t & (1 << k))
         for k in range(len(chords))]
ep = [pools[k] for k in ids(ears)]

def hit(t):
    p = 0
    for k in ids(t):
        p |= pools[k]
    return p

I = [hit(t) for t in T]
D = [ALL ^ p for p in I]
tt = np.array(T, dtype=np.uint64)
idx = {t:i for i,t in enumerate(T)}
maps = [[bit[tuple(sorted(((a+sg*i) % n, (a+sg*j) % n)))] for i,j in chords]
        for sg in (-1, 1) for a in range(n)]
orbit_id = [-1]*len(T)
orbits = {}
for i,t in enumerate(T):
    if orbit_id[i] >= 0:
        continue
    ks = list(ids(t))
    images = {idx[sum(g[k] for k in ks)] for g in maps}
    assert i == min(images)
    orbits[i] = sum(1 << j for j in images)
    for j in images:
        assert orbit_id[j] == -1
        orbit_id[j] = i
assert sum(q.bit_count() for q in orbits.values()) == len(T)

def hall(R, K):
    free = R
    partner = {}
    fallback = False
    for j in ids(K):
        z = D[j] & free
        if z:
            b = z & -z
            partner[j] = b
            free ^= b
        elif D[j] & R:
            fallback = True
    if fallback and free:
        rows, cols = list(ids(R)), list(ids(K))
        graph = csr_matrix((tt[rows,None] & tt[cols][None,:]) == 0)
        M = maximum_bipartite_matching(graph, perm_type="column")
        free = R
        partner = {}
        for i,c in zip(rows,M):
            if c >= 0:
                j = cols[c]
                assert j not in partner and D[j] & (1 << i)
                partner[j] = 1 << i
                free ^= 1 << i
    X = front = free
    unseen = K
    while front and unseen:
        more = 0
        nxt = 0
        for j in ids(unseen):
            if D[j] & front:
                more |= 1 << j
                nxt |= partner[j]
        front = nxt & ~X
        X |= front
        unseen ^= more
    nu = len(partner)
    assert X.bit_count()-(K ^ unseen).bit_count() == R.bit_count()-nu
    return nu, X

def witness(X):
    xs = [T[i] for i in ids(X)]
    assert all(t & u for p,t in enumerate(xs) for u in xs[:p])
    N = {t for t in T[m:] if any(not t & u for u in xs)}
    F = xs + [t for t in T[m:] if t not in N]
    assert len(set(F)) == len(F) == len(xs)+s-len(N) > s
    assert all(t & u for p,t in enumerate(F) for u in F[:p])
    print("COUNTEREXAMPLE n,ear,|X|,|N_S(X)|,|F|:",
          n, (0,2), len(xs), len(N), len(F))
    print("X chord lists:", [[chords[k] for k in ids(t)] for t in xs], flush=True)
    raise SystemExit

def pack(U, A, style):
    P = U & ~A
    left = s-A.bit_count()
    size = P.bit_count()
    if size <= left:
        return 0
    if style == 0:
        first, second, third = sorted(ep, key=lambda e:(e & P).bit_count(),
                                      reverse=True)[:3]
    else:
        first = S
        Q = P & O
        second, third = sorted(ep, key=lambda e:(e & Q).bit_count(),
                               reverse=True)[:2]
    while left and size > left:
        q = P & first or P & second or P
        b = q & -q
        P ^= b
        size -= 1
        v = D[b.bit_length()-1] & P
        while v:
            q = v & second or v & third or v
            b = q & -q
            P ^= b
            size -= 1
            v &= D[b.bit_length()-1]
        left -= 1
    # If size <= left, use singleton classes for the remainder.
    return 0 if size <= left else P

stats = Counter()
class Budget(Exception):
    pass

def search(U, A, deadline):
    if monotonic() >= deadline:
        raise Budget
    stats["nodes"] += 1
    R, K = U & O, U & S
    h = s-K.bit_count()
    if (A & O).bit_count() > h:
        witness(A & O)
    if R.bit_count() <= h:
        stats["count"] += 1
        return
    B = pack(U, A, 0)
    if B and B.bit_count() > 5:
        B2 = pack(U, A, 1)
        if B2.bit_count() < B.bit_count():
            B = B2
    if not B:
        stats["packing"] += 1
        return
    nu, X = hall(R, K)
    if R.bit_count()-nu <= h:
        stats["matching"] += 1
        return
    assert not (A & O) & ~X
    if not any(D[i] & X for i in ids(X)):
        witness(X)
    # Outsiders outside X have distinct matched star partners outside N_K(X).
    # If any were selected, replacing them by their partners preserves size.
    U = X | K
    B &= U
    if not B:
        stats["packing_after_hall"] += 1
        return
    stats["branches"] += 1
    anchor = (A & -A).bit_length()-1
    order = sorted(ids(B), key=lambda i: (
        anchor >= 0 and not T[i] & T[anchor] & ears,
        (D[i] & U).bit_count(), -i), reverse=True)
    for i in order:
        b = 1 << i
        search(U & I[i], A | b, deadline)
        U ^= b
    # The all-excluded child has at most one member per packed class.

nu, X = hall(O, S)
print("root n, outsiders, star, matching, deficiency, |alternating X|, dihedral orbits:",
      n, m, s, nu, m-nu, X.bit_count(), len(orbits), flush=True)
pairs = sum((I[i] & O & ~hit(T[i] & ears)).bit_count() for i in range(m))
print("outsider seed pairs sharing a chord but no ear:", pairs//2, flush=True)
assert pairs % 2 == 0

first = min(range(m), key=lambda i: (I[i].bit_count(), i))
js = sorted(ids(I[first] & O & ~hit(T[first] & ears)),
            key=lambda j: ((I[first] & I[j]).bit_count(), j))
for j in dict.fromkeys((js[0], js[len(js)//2], js[-1])):
    P = I[first] & I[j]
    R,K = P & O,P & S
    nu,_ = hall(R,K)
    stats.clear()
    try:
        search(P, (1 << first) | (1 << j), min(end,monotonic()+6))
        status = "EXHAUSTED"
    except Budget:
        status = "TIMEOUT"
    print("seed ids, |R|, |K|, matching, relaxed gain:",
          first, j, R.bit_count(), K.bit_count(), nu,
          P.bit_count()-nu-s, status, dict(stats), flush=True)

rem = ALL
done = []
deferred = set()
attempts = Counter()
stats.clear()
try:
    while True:
        if monotonic() >= end:
            raise Budget
        B = pack(rem, 0, 0)
        if not B:
            print("UNRESTRICTED n=12 EXHAUSTED: root disjoint-class cover;",
                  "maximum gain 0, maximum size", s, flush=True)
            break
        candidates = {orbit_id[i] for i in ids(B)} - deferred
        if not candidates:
            nu, X = hall(rem & O, rem & S)
            if rem.bit_count()-nu <= s:
                print("UNRESTRICTED n=12 EXHAUSTED: root Hall bound;",
                      "maximum gain 0, maximum size", s, flush=True)
                break
            deferred.clear()
            candidates = {orbit_id[i] for i in ids(B)}
        rank = sorted(candidates, key=lambda i: (
            attempts[i], (I[i] & rem).bit_count(), -orbits[i].bit_count(), i))
        for i in rank[:12]:
            if monotonic() >= end:
                raise Budget
            attempts[i] += 1
            cap = min(end, monotonic()+min(35, 3*2**min(attempts[i]-1,4)))
            try:
                search(rem & I[i], 1 << i, cap)
            except Budget:
                deferred.add(i)
                continue
            assert not orbits[i] & ~rem
            rem ^= orbits[i]
            done.append(i)
            if len(done) % 40 == 0:
                print("completed orbits, remaining objects, nodes:",
                      len(done), rem.bit_count(), stats["nodes"], flush=True)
except Budget:
    print("UNRESTRICTED n=12 TIMEOUT; only completed orbits excluded.", flush=True)
print("completed orbit representatives (sorted triangulation ids):", done)
print("remaining objects, deferred but not excluded, stats:",
      rem.bit_count(), sorted(deferred), dict(stats), flush=True)
```
