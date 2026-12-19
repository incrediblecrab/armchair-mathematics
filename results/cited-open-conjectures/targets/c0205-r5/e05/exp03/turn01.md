```python
from collections import Counter
from itertools import combinations, permutations
from pysat.solvers import Minisat22

I = range(8)
X = [sum(1 << j for j in I if 1 <= (j-i) % 9 <= 4 and (i,j) != (0,4)) for i in I]
Y = [sum(1 << j for j in I if (i,j) != (0,3) and
         ((i//3 == j//3 and (j-i) % 3 == 1) or (j//3-i//3) % 3 == 1)) for i in I]

def transpose(rows):
    return [sum(((r >> j) & 1) << i for i,r in enumerate(rows)) for j in range(len(rows))]

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def rectangle(a,b):
    return sum(b << (8*i) for i in bits(a))

XT, YT = transpose(X), transpose(Y)
tails = [i for i in I if X[i].bit_count() == 3]
heads = [j for j in I if YT[j].bit_count() == 3]
row = [5-r.bit_count() for r in Y]
col = [5-r.bit_count() for r in XT]
assert len(tails) == len(heads) == 5 and sum(row) == sum(col) == 13
print("forward tails, heads; heavy row, column sums:", tails, heads, row, col)

def halfcuts(rows):
    out = [0]*256
    for p in range(1,256):
        b = p & -p
        out[p] = out[p ^ b] | rows[b.bit_length()-1]
    result = [[] for _ in range(4)]
    for s in range(256):
        if s.bit_count() > 3:
            continue
        live = 255 ^ s
        p = live
        while True:
            q = live ^ p
            if not out[p] & q:
                result[s.bit_count()].append((p,s,q))
            if not p:
                break
            p = (p-1) & live
    return result

cx, cy = halfcuts(X), halfcuts(Y)
cuts = []
for r in range(4):
    for px,sx,qx in cx[r]:
        for py,sy,qy in cy[3-r]:
            if not (px | py) or not (qx | qy):
                continue
            # At most the total column capacity outside qx can absorb
            # heavy arcs from py without crossing this rectangle.
            lb = max(0, sum(row[i] for i in bits(py)) -
                        sum(col[j] for j in bits(255 ^ qx)))
            cuts.append((rectangle(px,qy), rectangle(py,qx), lb,
                         px | (py << 8), sx | (sy << 8)))
print("ordered cuts with no internal crossing:", len(cuts))

def exact(solver, vs, d):
    for c in combinations(vs, d+1):
        solver.add_clause([-v for v in c])
    for c in combinations(vs, len(vs)-d+1):
        solver.add_clause(list(c))

def graph(fwd,H):
    return ([X[i] | ((1 << (8+fwd[i])) if i in fwd else 0) for i in I] +
            [(Y[i] << 8) | ((H >> (8*i)) & 255) for i in I])

def deletion_profile(rows):
    rev = transpose(rows)
    def reaches_all(adj,live):
        seen = front = live & -live
        while front:
            nxt = 0
            for u in bits(front):
                nxt |= adj[u]
            front = nxt & live & ~seen
            seen |= front
        return seen == live
    profile = []
    for d in range(4):
        passed = 0
        for S in combinations(range(16),d):
            live = 65535 ^ sum(1 << i for i in S)
            passed += reaches_all(rows,live) and reaches_all(rev,live)
        profile.append(passed)
    return profile

strong = hits = tried = 0
hist = Counter()
bounds = Counter()
baseline = None
for perm in permutations(heads):
    tried += 1
    fwd = dict(zip(tails,perm))
    F = sum(1 << (8*x+y) for x,y in fwd.items())
    allowed = ((1 << 64)-1) ^ sum(1 << (8*y+x) for x,y in fwd.items())
    rects = {}
    for blocked,R,lb,p,s in cuts:
        if F & blocked:
            continue
        if R:
            bounds[lb] += 1
        key = R & allowed
        if key not in rects or lb > rects[key][0]:
            rects[key] = (lb,p,s)
    hist[sum(bool(R) and lb <= 1 for R,(lb,p,s) in rects.items())] += 1

    with Minisat22() as sat:
        for i in I:
            exact(sat,[8*i+j+1 for j in I if allowed >> (8*i+j) & 1],row[i])
        for j in I:
            exact(sat,[8*i+j+1 for i in I if allowed >> (8*i+j) & 1],col[j])
        for R in rects:
            sat.add_clause([e+1 for e in bits(R)])
        if not sat.solve():
            continue
        strong += 1
        if baseline is None:
            H = sum(1 << (v-1) for v in sat.get_model() if 1 <= v <= 64
                    and allowed >> (v-1) & 1)
            baseline = graph(fwd,H)

        # Each selected arc must have a private rectangle in the SAME model.
        witnesses = [[] for _ in range(64)]
        fresh = 64
        for R,(lb,p,s) in rects.items():
            if lb > 1:
                continue
            for e in bits(R):
                fresh += 1
                witnesses[e].append(fresh)
                sat.add_clause([-fresh,e+1])
                for other in bits(R ^ (1 << e)):
                    sat.add_clause([-fresh,-(other+1)])
        for e in bits(allowed):
            sat.add_clause([-(e+1)] + witnesses[e])
        if sat.solve():
            hits += 1
            if hits == 1:
                H = sum(1 << (v-1) for v in sat.get_model() if 1 <= v <= 64
                        and allowed >> (v-1) & 1)
                rows = graph(fwd,H)
                print("HIT row masks:", rows, "deletion passes:", deletion_profile(rows))
                for e in bits(H):
                    p,s = next((p,s) for R,(_,p,s) in rects.items() if R & H == 1 << e)
                    print("private arc, P, S:", (8+e//8,e%8), list(bits(p)), list(bits(s)))

print("bijections tested / admitting strong completion / admitting all 13 private:", tried,strong,hits)
print("histogram (#distinct nonempty rectangles with lower bound <= 1 : #bijections):", dict(hist))
print("nonempty raw rectangle occurrences by crossing lower bound:", sorted(bounds.items()))
if baseline is not None:
    target = [1,16,120,560]
    profile = deletion_profile(baseline)
    assert profile == target
    critical = Counter()
    for u,m in enumerate(baseline):
        for v in bits(m):
            copy = baseline[:]
            copy[u] ^= 1 << v
            if deletion_profile(copy) != target:
                critical["heavy" if u >= 8 and v < 8 else "nonheavy"] += 1
    print("first strong control: row masks, deletion passes, critical nonheavy/heavy:",
          baseline, profile, (critical["nonheavy"],critical["heavy"]))
```
