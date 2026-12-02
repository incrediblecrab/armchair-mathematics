```python
from functools import cache
from itertools import combinations
from threading import Timer
from time import monotonic
import base64, hashlib, tempfile, zlib
from pathlib import Path
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

start = monotonic()
chords = [(a, b) for a, b in combinations(range(10), 2) if 1 < b-a < 9]
bit = {c: 1 << i for i, c in enumerate(chords)}
ear = bit[1, 9]
ears = sum(bit[tuple(sorted(((i-1) % 10, (i+1) % 10)))] for i in range(10))

@cache
def triangulate(a, b):
    if b-a <= 2:
        return (0,)
    return tuple(x | y | bit.get((a, k), 0) | bit.get((k, b), 0)
                 for k in range(a+1, b)
                 for x in triangulate(a, k) for y in triangulate(k, b))

def valid(m):
    if m < 0 or m >> 35 or m.bit_count() != 7:
        return False
    ds = [c for c in chords if bit[c] & m]
    return not any(a < c < b < d or c < a < d < b
                   for (a, b), (c, d) in combinations(ds, 2))

raw = sorted(triangulate(0, 9))
assert len(chords) == 35 and len(raw) == len(set(raw)) == 1430
assert all(valid(m) and (m & ears).bit_count() >= 2 for m in raw)

# Fixed ordering for reproducing both the CNF and the coloring proof.
degree = {m: sum(bool(m & t) for t in raw)-1 for m in raw}
M = sorted(raw, key=lambda m: (-degree[m], m))
N = len(M)
ALL = (1 << N)-1
S = [sum(1 << i for i, m in enumerate(M) if m & (1 << d)) for d in range(35)]
E = S[ear.bit_length()-1]
D = [sum(1 << j for j, t in enumerate(M) if not m & t) for m in M]
A = [ALL ^ (D[i] | (1 << i)) for i in range(N)]
assert E.bit_count() == max(s.bit_count() for s in S) == 429
assert all(a.bit_count() == degree[m] for a, m in zip(A, M))

def check_witness(f):
    assert len(f) == len(set(f)) == 430 and all(valid(m) for m in f)
    assert sum(bool(m & ear) for m in f) >= 86
    hits = sum(bool(x & y) for x, y in combinations(f, 2))
    assert hits == 92235
    print("SAT; distinct valid masks=430; nonzero pairwise ANDs=", hits)
    print("Masks in decimal, bit 0 = first lexicographic chord:", sorted(f), flush=True)

def retain(name, data):
    packed = zlib.compress(data, 9)
    with tempfile.NamedTemporaryFile(prefix=name, suffix=".zlib", delete=False) as out:
        out.write(packed)
        path = out.name
    assert zlib.decompress(Path(path).read_bytes()) == data
    print("Certificate:", path, "raw bytes:", len(data),
          "raw SHA256:", hashlib.sha256(data).hexdigest(), flush=True)
    if len(packed) <= 12000:
        print("zlib/base64:", base64.b64encode(packed).decode(), flush=True)

clauses = [[-i-1, -j-1] for i in range(N) for j in range(i) if M[i] & M[j] == 0]
nconf = len(clauses)
assert 2*nconf == sum(d.bit_count() for d in D)
eq = CardEnc.equals(lits=list(range(1, N+1)), bound=430, top_id=N,
                    encoding=EncType.cardnetwrk)
lo = CardEnc.atleast(lits=[i+1 for i, m in enumerate(M) if m & ear],
                     bound=86, top_id=eq.nv, encoding=EncType.cardnetwrk)
clauses.extend(eq.clauses)
clauses.extend(lo.clauses)
print("Triangulations:", N, "ear star:", E.bit_count(), "forbidden pairs:", nconf,
      "CNF variables:", lo.nv, "CNF clauses:", len(clauses), flush=True)

with Solver(name="g4", bootstrap_with=clauses, with_proof=True) as sat:
    clock = Timer(20, sat.interrupt)
    clock.start()
    try:
        answer = sat.solve_limited(expect_interrupt=True)
    finally:
        clock.cancel()
        clock.join()
    print("Glucose:", answer, sat.accum_stats(), flush=True)
    if answer is True:
        model = set(sat.get_model())
        check_witness([m for i, m in enumerate(M, 1) if i in model])
    elif answer is False:
        retain("decagon-drat-", ("\n".join(sat.get_proof())+"\n").encode())
del clauses, eq, lo

if answer is None:
    # Exact fallback for the same SAT constraints. At a node P contains the
    # candidates for the remaining k selections. Cover part of P with k-1
    # classes, each consisting of mutually chord-disjoint triangulations.
    # A model must select an uncovered vertex. Branch on the first such vertex.
    proof = bytearray()
    stats = {"nodes": 0, "count_leaves": 0, "color_leaves": 0, "max_depth": 0}
    root = [0, 0]
    deadline = start + 255

    def uncovered(P, k, d):
        R = P
        for slots in range(k-1, 0, -1):
            if R.bit_count() <= slots:
                return 0  # use singleton classes
            preferred = R & S[d]
            v = (preferred & -preferred) if preferred else (R & -R)
            can = R
            used_chords = 0
            while v:
                i = v.bit_length()-1
                assert not (used_chords & M[i])
                used_chords |= M[i]
                R ^= v
                can &= D[i]
                v = can & -can
        return R

    class Witness(Exception):
        pass

    def search(P, k, need, common, chosen):
        stats["nodes"] += 1
        stats["max_depth"] = max(stats["max_depth"], len(chosen))
        if stats["nodes"] % 64 == 0 and monotonic() >= deadline:
            raise TimeoutError
        if P.bit_count() < k or (P & E).bit_count() < need or need > k:
            proof.append(255)
            stats["count_leaves"] += 1
            return
        if k == 0:
            raise Witness([M[i] for i in chosen])
        if not chosen:
            d = ear.bit_length()-1
        else:
            ds = [i for i in range(35) if common & (1 << i)] if common else range(35)
            d = max(ds, key=lambda i: (P & S[i]).bit_count())
        proof.append(d)
        Q = uncovered(P, k, d)
        if not chosen:
            root[1] = Q.bit_count()
            print("Root branches:", root[1], flush=True)
        if not Q:
            stats["color_leaves"] += 1
        while Q:
            v = Q & -Q
            i = v.bit_length()-1
            Q ^= v
            P ^= v
            search(P & A[i], k-1, max(0, need-int(bool(M[i] & ear))),
                   common & M[i], chosen + (i,))
            if not chosen:
                root[0] += 1

    try:
        search(ALL, 430, 86, (1 << 35)-1, ())
    except TimeoutError:
        print("UNKNOWN; complete root branches:", root[0], "/", root[1], stats)
    except Witness as w:
        check_witness(w.args[0])
    else:
        print("UNSAT by exhaustive coloring tree:", stats, flush=True)
        # Preorder bytes: 255 = count-infeasible leaf; otherwise byte d is
        # the preferred chord for uncovered(). Children are in increasing
        # index order on Q, excluding each earlier child from later branches.
        retain("decagon-color-proof-", bytes(proof))
print("Elapsed seconds:", round(monotonic()-start, 2), flush=True)
```
