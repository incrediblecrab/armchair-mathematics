```python
from pathlib import Path
from itertools import chain
from collections import Counter, defaultdict
from hashlib import sha256
import pickle
from pysat.solvers import Glucose3

root = Path("/tmp/mc4-ap9-parent-c_hxtvoz")
with (root / "state.pkl").open("rb") as f:
    idx, cuts, blocks, rounds, singles = pickle.load(f)
assert idx == 20475 and len(cuts) == 5819
P = [int(x, 16) for x in (
    "2dffc0 3ffe00 1fff00 5bff8 3ffc0 16ffe b7ff ff80 7fd0 3fe0 ff0 fc0 "
    "7e0 290 1c8 a4 52 29 0 0 0 0 0 0").split()]
free = [None] + [(x, y) for y in range(24, 28) for x in range(y)]

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def forced_copy(A, lo, hi, red):
    # Use only comparisons true for every placement in the guard range.
    succ = [0] * 28
    pred = [0] * 28
    for x in range(28):
        for y in range(28):
            if (x < y if (x < 24) == (y < 24) else
                x < lo[y-24] if x < 24 else hi[x-24] <= y):
                succ[x] |= 1 << y
                pred[y] |= 1 << x
    out = [v & w for v, w in zip(A, succ)]
    if red:
        return any(out[a] & out[c] for a in range(28)
                   for b in bits(out[a]) for c in bits(out[b]))
    # Grow from the middle edge (ranks 5,6), prepending 4,7,3,8,2,9,1.
    states = {(l, h) for l in range(28) for h in bits(out[l])}
    for step in range(7):
        if step % 2 == 0:
            states = {(x, h) for l, h in states for x in bits(pred[l] & A[h])}
        else:
            states = {(l, y) for l, h in states for y in bits(succ[h] & A[l])}
        if not states:
            break
    return bool(states)

old = [[0] * 28 for _ in range(2)]
for i in range(24):
    for j in range(i+1, 24):
        r = (P[i] >> (j-i-1)) & 1
        old[r][i] |= 1 << j
        old[r][j] |= 1 << i

hist = Counter()
split = 0
for clause in sorted(cuts):
    terms = [v for v in clause if abs(v) <= 102]
    assert terms and all((v < 0) == (terms[0] < 0) for v in terms)
    red = terms[0] < 0
    A = old[red].copy()
    used = set()
    for v in terms:
        x, y = free[abs(v)]
        A[x] |= 1 << y
        A[y] |= 1 << x
        used.update(z-24 for z in (x, y) if z >= 24)
    lo, hi = [0] * 4, [24] * 4
    for v in clause:
        if abs(v) > 102:
            a, h0 = divmod(abs(v)-103, 24)
            if v < 0:
                lo[a] = max(lo[a], h0+1)
            else:
                hi[a] = min(hi[a], h0)
    for a in range(1, 4):
        lo[a] = max(lo[a], lo[a-1])
    for a in (2, 1, 0):
        hi[a] = min(hi[a], hi[a+1])
    assert all(l <= h for l, h in zip(lo, hi))
    if not forced_copy(A, lo, hi, red):
        # A merged one-new-vertex clause can have different witnesses
        # on adjacent gaps. Verify its entire interval separately.
        assert len(used) == 1, clause
        a, = used
        for g in range(lo[a], hi[a]+1):
            l, h = lo.copy(), hi.copy()
            l[a] = h[a] = g
            assert forced_copy(A, l, h, red), (clause, g)
        split += 1
    hist[("red" if red else "blue", len(used))] += 1
print("Independently validated copy clauses:", sorted(hist.items()),
      "requiring gap splitting:", split, flush=True)

def ge(a, h):
    return 102 + 24*a + h

base = [(-ge(a, h+1), ge(a, h)) for a in range(4) for h in range(1, 24)]
base += [(-ge(a, h), ge(a+1, h)) for a in range(3) for h in range(1, 25)]
cnf = base + sorted(cuts)  # No assumption cores or solver-learned clauses.
def line(c):
    return " ".join(map(str, (*c, 0))) + "\n"

cnf_bytes = (f"p cnf 198 {len(cnf)}\n" + "".join(map(line, cnf))).encode()
(root / "checked.cnf").write_bytes(cnf_bytes)
with Glucose3(bootstrap_with=cnf, with_proof=True) as s:
    assert not s.solve()
    proof = s.get_proof()
assert proof is not None

# Independent reverse-unit-propagation checker. Keeping deleted clauses
# is sound: every retained addition has itself already passed RUP.
W, db, units = defaultdict(list), [], []
def add(c):
    c = list(dict.fromkeys(c))
    if any(-l in c for l in c):
        return
    if len(c) == 1:
        units.append(c[0])
    elif c:
        for l in c[:2]:
            W[l].append(len(db))
        db.append(c)

def rup(c):
    val, trail = [0] * 199, []
    for l in chain(units, (-v for v in c)):
        v = val[abs(l)]
        if v == -l:
            return True
        if not v:
            val[abs(l)] = l
            trail.append(l)
    for true_lit in trail:
        false_lit = -true_lit
        bucket = W[false_lit]
        i = 0
        while i < len(bucket):
            ci = bucket[i]
            d = db[ci]
            if d[0] == false_lit:
                d[0], d[1] = d[1], d[0]
            assert d[1] == false_lit
            other = d[0]
            if val[abs(other)] != other:
                for k in range(2, len(d)):
                    z = d[k]
                    if val[abs(z)] != -z:
                        d[1], d[k] = z, false_lit
                        W[z].append(ci)
                        bucket[i] = bucket[-1]
                        bucket.pop()
                        break
                else:
                    if val[abs(other)] == -other:
                        return True
                    val[abs(other)] = other
                    trail.append(other)
                    i += 1
                    continue
                continue
            i += 1
    return False

for c in cnf:
    add(c)
checked = []
for raw in chain(proof, ["0"]):
    tok = raw.split()
    if not tok or tok[0] == "d":
        continue
    seq = list(map(int, tok))
    assert seq[-1] == 0
    c = seq[:-1]
    assert rup(c), ("RUP failed", len(checked)+1, c)
    checked.append(line(c))
    if not c:
        break
    add(c)
assert checked[-1] == "0\n"
proof_bytes = "".join(checked).encode()
(root / "checked.drup").write_bytes(proof_bytes)
print("UNSAT without blocking cores or placement assumptions;",
      len(base), "order clauses +", len(cuts), "copy clauses;",
      len(checked), "verified RUP additions including empty clause")
print("Certificate directory:", root)
print("checked.cnf SHA-256:", sha256(cnf_bytes).hexdigest())
print("checked.drup SHA-256:", sha256(proof_bytes).hexdigest())
```
