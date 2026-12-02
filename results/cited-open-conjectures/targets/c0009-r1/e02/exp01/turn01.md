```python
from itertools import combinations
from collections import Counter, deque
import base64, hashlib, zlib
import numpy as np
from pysat.solvers import Minisat22

def bits(rows):
    return np.array([[c == "1" for c in r] for r in rows.split()], dtype=bool)

U = bits("000011 001111 111111 111111")
V = bits("111111 110111 001111 001111 000011 000001")
W = bits("1111 1111 1110 1110 1100 1100")
A = np.zeros((20, 20), dtype=bool)
s0, s1, s2, s3 = map(lambda ab: slice(*ab), [(0,4),(4,10),(10,16),(16,20)])
A[s0,s1], A[s1,s2], A[s2,s3] = U, V, W
A[s0,s2] = A[s1,s3] = True
A[s0,s3] = ~(U @ V @ W)
A = A | A.T

# Independent, literal subset count; does not use any SAT clause templates.
def counts(B):
    D = R = C = 0
    for a,b,c,d,e,f,g in combinations(range(len(B)), 7):
        D += not (B[a,g] or B[g,b] or B[b,f] or B[f,c] or B[c,e] or B[e,d])
        R += not (B[g,a] or B[a,f] or B[f,b] or B[b,e] or B[e,c] or B[c,d])
    for a,b,c,d in combinations(range(len(B)), 4):
        C += int(B[a,b] and B[b,c] and B[c,d] and B[d,a])
    return D,R,C

seed_counts = counts(A)
print("K20 seed (direct,reflected,cycle):", seed_counts, flush=True)
assert seed_counts == (0,0,0)

walks = [(0,6,1,5,2,4,3), (6,0,5,1,4,2,3), (0,1,2,3,0)]
subsets = {k: np.array(list(combinations(range(21), k)), dtype=np.int16)
           for k in (4,7)}
assert [len(subsets[k]) for k in (7,4)] == [116280,5985]

# Each template records fixed core edges, unknown signed spokes, and a
# witness label (type in the high bits, 21-bit vertex mask in the low bits).
templates = [[] for _ in range(4)]
for t,walk in enumerate(walks):
    k = 4 if t == 2 else 7
    all_s = subsets[k]
    modes = (all_s[:,0] == 0).astype(int) + 2*(all_s[:,-1] == 20)
    for mode in range(4):
        S = all_s[modes == mode]
        fixed, spokes = [], []
        outer_used = False
        for i,j in zip(walk,walk[1:]):
            i,j = sorted((i,j))
            left = bool(mode & 1) and i == 0
            right = bool(mode & 2) and j == k-1
            if left and right:
                outer_used = True
            elif left:
                spokes.append(S[:,j])
            elif right:
                spokes.append(19 + S[:,i])
            else:
                fixed.append(21*S[:,i] + S[:,j])
        assert outer_used == (mode == 3)
        assert len(spokes) in ((0,) if mode == 0 else (1,2))
        if t == 2:
            spokes = [-x for x in spokes]
        labels = (t << 21) + (1 << S.astype(np.int32)).sum(axis=1)
        templates[mode].append((t, np.stack(fixed), spokes, labels))

def implications(clauses):
    g = {s*i: {} for i in range(1,39) for s in (1,-1)}
    for (p,q),label in clauses.items():
        g[-p].setdefault(q,label)
        g[-q].setdefault(p,label)
    return g

def path(g, start, end):
    prev = {start: None}
    todo = deque([start])
    while todo:
        a = todo.popleft()
        for b in sorted(g[a]):
            if b in prev:
                continue
            prev[b] = a
            if b == end:
                out = []
                while b != start:
                    a = prev[b]
                    out.append((b,g[a][b]))
                    b = a
                return out[::-1]
            todo.append(b)
    return None

def contradiction(clauses):
    g = implications(clauses)
    best = None
    for x in range(1,39):
        p = path(g,x,-x)
        if p is None:
            continue
        q = path(g,-x,x)
        if q is not None and (best is None or len(p)+len(q) < best[0]):
            best = len(p)+len(q),x,p,q
    assert best is not None
    return best[1:]

def decode(label):
    t = label >> 21
    return t, [v for v in range(21) if label & (1 << v)]

# Replay each implication from its forbidden vertex subset, not the SAT CNF.
def replay(B, outer, start, steps):
    src = start
    for dst,label in steps:
        t,S = decode(label)
        assert len(S) == (4 if t == 2 else 7)
        if t == 2:
            walk = S + S[:1]
        else:
            a,b,c,d,e,f,g = S if t == 0 else S[::-1]
            walk = [a,g,b,f,c,e,d]
        clause = []
        for u,v in zip(walk,walk[1:]):
            u,v = sorted((u,v))
            if (u,v) == (0,20):
                assert outer == int(t == 2)
            elif u == 0 or v == 20:
                var = v if u == 0 else 19+u
                clause.append(-var if t == 2 else var)
            else:
                assert bool(B[u,v]) == (t == 2)
        if len(clause) == 1:
            clause *= 2
        assert sorted(clause) == sorted((-src,dst))
        src = dst
    assert src == -start

core_types = Counter()
admissible = {d: [] for d in range(20)}
outcomes = Counter()
examples = {}
proof_lengths = Counter()
archive = bytearray()
first_hit = None

for deleted in range(20):
    rest = [i for i in range(20) if i != deleted]
    for cut in range(19):
        order = rest[cut:] + rest[:cut]
        B = np.zeros((21,21), dtype=bool)
        B[1:20,1:20] = A[np.ix_(order,order)]
        flat = B.ravel()
        bad = tuple(bool(np.any(np.all(flat[I] == (t == 2), axis=0)))
                    for t,I,_,_ in templates[0])
        core_types[bad] += 1
        assert not bad[2]
        if any(bad):
            continue
        admissible[deleted].append(cut)
        common, red_outer, blue_outer = {}, {}, {}
        for mode in (1,2,3):
            for t,I,spokes,labels in templates[mode]:
                target = (common if mode != 3 else
                          blue_outer if t == 2 else red_outer)
                ok = np.flatnonzero(np.all(flat[I] == (t == 2), axis=0))
                for i in ok:
                    p,q = int(spokes[0][i]), int(spokes[-1][i])
                    target.setdefault((min(p,q),max(p,q)), int(labels[i]))
        for outer,extra in enumerate((red_outer,blue_outer)):
            clauses = common | extra
            with Minisat22(bootstrap_with=list(clauses)) as solver:
                sat = solver.solve()
                model = set(solver.get_model()) if sat else None
            outcomes[outer,sat] += 1
            if sat:
                H = B.copy()
                H[0,20] = H[20,0] = bool(outer)
                for i in range(1,20):
                    H[0,i] = H[i,0] = i in model
                    H[i,20] = H[20,i] = 19+i in model
                if first_hit is None:
                    certificate = counts(H)
                    assert certificate == (0,0,0)
                    first_hit = deleted,cut,outer,certificate
                    print("K21 HIT (deleted,cut,outer,counts):", first_hit)
                    print("Ordered blue adjacency matrix:")
                    print("\n".join("".join(str(int(v)) for v in row) for row in H),
                          flush=True)
            else:
                x,p,q = contradiction(clauses)
                replay(B,outer,x,p)
                replay(B,outer,-x,q)
                proof_lengths[len(p)+len(q)] += 1
                archive.extend((deleted,cut,outer,x,len(p),len(q)))
                for _,label in p+q:
                    archive.extend(label.to_bytes(3,"little"))
                if outer not in examples:
                    def readable(steps):
                        return [(dst,"DRC"[decode(lab)[0]],decode(lab)[1])
                                for dst,lab in steps]
                    examples[outer] = deleted,cut,x,readable(p),readable(q)

print("380 core classifications (contains direct/reflected/blue):", dict(core_types))
print("Admissible deletion/cut pairs:", sum(map(len,admissible.values())))
print("Zero-based cut offsets by deleted original vertex:", admissible)
print("Extension counts (outer: 0 red, 1 blue; satisfiable?):", dict(outcomes))
print("First hit:", first_hit)
print("Checked contradiction lengths (total implications):", dict(sorted(proof_lengths.items())))
print("One replayed contradiction per outer color (deleted,cut,x,x->-x,-x->x):", examples)
print("All UNSAT certificates: records [deleted,cut,outer,x,lenP,lenQ] as six bytes,"
      " then lenP+lenQ three-byte little-endian labels (type<<21 | vertex mask)."
      " Start each path at x or -x; each label uniquely determines the next literal.")
print("Raw archive bytes and SHA256:",len(archive),hashlib.sha256(archive).hexdigest())
print("zlib+base85 archive:",base64.b85encode(zlib.compress(archive,9)).decode())
```
