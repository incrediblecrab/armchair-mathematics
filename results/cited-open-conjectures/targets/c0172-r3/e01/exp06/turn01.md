```python
from itertools import product
from collections import defaultdict, deque

# Old rim I, new rim O; both numbered cyclically. Start at (I_r,O_0).
# For a certificate covering every guard subset, require ALL eligible
# triangles rainbow, but credit NO guard colors toward sleeve satisfaction.
# Restrict exported rims to proper rims; do not require a proper graph coloring.
C = range(4)
J = range(5)
ALL = 15
def mask(xs):
    m = 0
    for x in xs:
        m |= 1 << x
    return m
def collapse(m):
    return ALL if m.bit_count() >= 3 else m
def norm(p):
    order = list(dict.fromkeys(p))
    order += [c for c in C if c not in order]
    return tuple(order.index(c) for c in p), tuple(order.index(c) for c in C)

rims = [p for p in product(C, repeat=5) if all(p[j] != p[j-1] for j in J)]
patterns = sorted({norm(p)[0] for p in rims})
rename = {}
for p in rims:
    q, perm = norm(p)
    rename[p] = q, [collapse(mask(perm[c] for c in C if m >> c & 1)) for m in range(16)]

# Each cap guard is one vertex inserted in a wheel face, adjacent to its
# three corners. Separately find a depth-zero witness for every cap subset.
cap_witness = {}
for p in product(C, repeat=5):
    h = 3  # hub, by color symmetry
    if len(set(p)) < 3:
        continue
    for g in set(range(32)) - cap_witness.keys():
        faces = [(j, {h, p[j], p[(j+1)%5]}) for j in J if g >> j & 1]
        if any(len(s) != 3 for j,s in faces):
            continue
        guard = {j: next(iter(set(C)-s)) for j,s in faces}
        if all(len({h,p[j-1],p[(j+1)%5]} |
                   {guard[k] for k in (j,(j-1)%5) if k in guard}) >= 3 for j in J):
            cap_witness[g] = (p, h, guard)
print("Depth-zero witnessed cap masks:", len(cap_witness), "/ 32",
      "; fully guarded witness:", cap_witness.get(31))

# Common cap start for positive depths: ignore guards, even when present.
# The hub already sees three colors. Rim vertices need not yet succeed.
start = set()
for p in patterns:
    for h in C:
        if h not in p and len(set(p)) >= 3:
            start.add((p, tuple(collapse(mask((h,p[j-1],p[(j+1)%5]))) for j in J)))

# Precompute the old-neighbor increment and the complete exported state
# for each permissible pair of rim assignments.
trans = defaultdict(list)
for r in J:
    i, o = r, 0
    cross = {(i,o)}
    guards = []
    for step in "OOOIIIOIOI":
        if step == "O":
            o = (o+1)%5
        else:
            k = (i+1)%5
            guards.append((i,k,o))
            i = k
        cross.add((i,o))
    assert (i,o) == (r,0) and len(cross) == 10 and len(guards) == 5
    for p in patterns:
        for q in rims:
            if any(len({p[a],p[b],q[z]}) < 3 for a,b,z in guards):
                continue
            gain = tuple(mask(q[b] for a,b in cross if a == j) for j in J)
            nq, ren = rename[q]
            nm = tuple(ren[mask([q[j-1],q[(j+1)%5]] +
                                [p[a] for a,b in cross if b == j])] for j in J)
            trans[p,r].append((gain,(nq,nm)))

# Build the state graph. A collapsed mask means success, not four actual
# colors. Every retiring vertex has degree >=3, as does each final rim vertex.
ids, states = {}, []
def intern(s):
    if s not in ids:
        ids[s] = len(states)
        states.append(s)
    return ids[s]
def pack(indices):
    v = 0
    for i in indices:
        v |= 1 << i
    return v
def bits(v):
    while v:
        t = v & -v
        yield t.bit_length()-1
        v ^= t

initial = pack(intern(s) for s in sorted(start))
succ = []
for p,m in states:  # list iterator includes newly interned states
    succ.append([pack(intern(s) for gain,s in trans[p,r]
                      if all((a|b).bit_count() >= 3 for a,b in zip(m,gain)))
                 for r in J])
accept = pack(k for k,(p,m) in enumerate(states) if m == (ALL,)*5)
def image(T,r):
    U = 0
    for k in bits(T):
        U |= succ[k][r]
    return U

print("Restricted but guard-subset-independent automaton:",
      "initial", initial.bit_count(), "reachable",len(states),
      "accepting",accept.bit_count(), flush=True)
for word in [(0,), (1,), (2,), (3,), (4,), (0,1,2,3,4), (0,2,4,1,3)]:
    history, counts = {}, []
    T, phase = initial, 0
    while (T,phase) not in history and len(counts) < 500:
        history[T,phase] = len(counts)
        counts.append((T.bit_count(),(T&accept).bit_count()))
        T = image(T,word[phase])
        phase = (phase+1)%len(word)
    print("period",word,"(total,fully satisfied)",counts[:12],
          "first repeat depths",history.get((T,phase)),len(counts))

# Decide all words at once if possible. Inclusion pruning is exact for
# finding a rejected suffix: images are monotone, so a failed suffix for B
# also fails for A whenever A is a subset of B. Start after one sleeve.
front = [(image(initial,r),(r,)) for r in J]
minimal = []
processed = 0
while front:
    front.sort(key=lambda t: t[0].bit_count())
    nxt = []
    for T,w in front:
        if not (T & accept):
            print("Restricted automaton rejects rotations",w,
                  "(NOT a graph counterexample)",flush=True)
            break
        if any((A&T) == A for A in minimal):
            continue
        minimal = [A for A in minimal if (A&T) != T]
        minimal.append(T)
        processed += 1
        nxt.extend((image(T,r),w+(r,)) for r in J)
    else:
        print("depth",len(front[0][1]),"expanded cumulative",processed,
              "minimal tables",len(minimal), "next",len(nxt),flush=True)
        if processed > 4000:
            print("Stopped antichain exploration at resource bound.")
            break
        front = nxt
        continue
    break
else:
    print("CERTIFIED: every positive-depth rotation word and every guard subset works.")
if minimal:
    print("minimal-table (size, accepting) histogram:")
    from collections import Counter
    print(sorted(Counter((a.bit_count(),(a&accept).bit_count()) for a in minimal).items())[:80])
```
