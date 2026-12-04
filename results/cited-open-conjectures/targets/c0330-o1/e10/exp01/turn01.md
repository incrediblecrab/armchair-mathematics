```python
from itertools import combinations
from collections import Counter
from pathlib import Path
from math import comb
import gzip, hashlib, json, tempfile, time
from pysat.solvers import Glucose3, Minisat22

out = Path(tempfile.mkdtemp(prefix="t2-cover2-"))
print("Certificate directory:", out, flush=True)

def checked_refutation(cnf):
    with Glucose3(bootstrap_with=cnf, with_proof=True) as g:
        assert g.solve() is False
        raw = g.get_proof()
    if [] in cnf:
        return [[]]
    additions = []
    with Minisat22(bootstrap_with=cnf) as check:
        for line in list(raw or []) + ["0"]:
            if line.startswith("d "):
                continue  # Retaining deleted clauses is sound for RUP.
            nums = list(map(int, line.split()))
            assert nums[-1] == 0
            c = nums[:-1]
            ok, _ = check.propagate(assumptions=[-lit for lit in c])
            assert not ok, ("non-RUP addition", c)
            additions.append(c)
            if not c:
                return additions
            check.add_clause(c)
    raise AssertionError("no checked empty clause")

def shapes():
    for s in range(4, 9):
        for d in range(1, 9):
            for ab in range(2):
                for neither in range(s + 1):
                    for only_a in range(s - neither + 1):
                        for only_b in range(s - neither - only_a + 1):
                            if only_b > only_a:
                                continue  # Exchange the names of the cover vertices.
                            both = s - neither - only_a - only_b
                            yield (s, d, ab, neither, only_a, only_b, both)

def fixed_J(key):
    s, d, ab, neither, a, b, both = key
    J = [(0, 1)] if ab else []
    v = 2 + neither
    for cnt, ends in [(a, (0,)), (b, (1,)), (both, (0, 1))]:
        for w in range(v, v + cnt):
            J.extend((u, w) for u in ends)
        v += cnt
    assert v == s + 2
    return J

def initial_core(key):
    s, d = key[:2]
    C = range(s + 2)
    J = fixed_J(key)
    deg = [sum(v in e for e in J) for v in C]
    # The named two-cover is built into J. Forbidding a one-cover
    # requires, for EACH v, at least one fixed J-edge disjoint from v.
    if any(all(v in e for e in J) for v in C):
        return "one-cover", [[]]
    if max(deg) > d:
        return "fixed-degree", [[]]
    if 0 not in deg:
        return "pending", None

    z = deg.index(0)
    # Use only the clauses for this isolated column and the d root edges.
    # In a root-edge deletion witness all d-1 other rows are forced,
    # leaving at most two deletions, both in J. X_i denotes the free
    # edge from row i to z; W_iv denotes deletion of column v.
    X = list(range(1, d + 1))
    cnf = [X.copy()]  # No isolate at z; root-z and all J-edges at z are absent.
    for i, x in enumerate(X):
        W = [1 + d + i * len(C) + v for v in C]
        cnf.append([-x, W[z]])
        cnf.extend([W[u], W[v]] for u, v in J)
        cnf.extend([-u, -v, -w] for u, v, w in combinations(W, 3))
    return "root-witness/isolate", cnf

counts, ordered, todo = Counter(), Counter(), Counter()
pending = []
digest = hashlib.sha256()
proof_steps = 0
start = time.monotonic()
with gzip.open(out / "initial-cores-and-rup.jsonl.gz", "wt", compresslevel=2) as f:
    for key in shapes():
        why, cnf = initial_core(key)
        counts[why] += 1
        ordered[why] += 1 + (key[4] != key[5])
        if cnf is None:
            pending.append(key)
            todo[key[:2]] += 1
            continue
        proof = checked_refutation(cnf)
        proof_steps += len(proof)
        record = json.dumps([key, why, cnf, proof], separators=(",", ":")) + "\n"
        digest.update(record.encode())
        f.write(record)
(out / "pending.json").write_text(json.dumps(pending))
assert sum(ordered.values()) == 16 * sum(comb(s + 3, 3) for s in range(4, 9))
print("Canonical shards:", dict(counts))
print("Ordered shards represented:", dict(ordered))
print("Verified proof additions including terminal empty clauses:", proof_steps)
print("Uncompressed certificate SHA256:", digest.hexdigest())
print("Pending canonical shards by s (columns d=1,...,8):")
for s in range(4, 9):
    print(s, [todo[s, d] for d in range(1, 9)])
print("Seconds:", round(time.monotonic() - start, 2))
```
