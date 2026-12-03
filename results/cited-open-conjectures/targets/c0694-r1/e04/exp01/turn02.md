```python
from itertools import combinations
from functools import reduce
from operator import or_
from collections import Counter, defaultdict

# Independent replay: enumerate in fixed slot order, testing intersections
# of actual finite-edge row masks. No SAT solver or search heuristic.
def match(v):
    if not v:
        yield ()
    else:
        for j in range(1, len(v)):
            for h in match(v[1:j] + v[j+1:]):
                yield ((v[0], v[j]),) + h

M = list(match(tuple(range(8))))
mi = {h:i for i,h in enumerate(M)}
edges = list(combinations(range(8), 2))
em = [sum(1 << edges.index(e) for e in h) for h in M]
through = [[i for i,m in enumerate(em) if m >> e & 1] for e in range(28)]

def factor(left, chosen=()):
    if not left:
        yield tuple(sorted(chosen))
        return
    e = (left & -left).bit_length()-1
    for i in through[e]:
        if em[i] & left == em[i]:
            yield from factor(left ^ em[i], chosen + (i,))

F = sorted(factor((1 << 28)-1))
fi = {f:i for i,f in enumerate(F)}
assert len(fi) == len(F) == 6240
S = []
for k in range(7):
    p = list(range(8))
    p[k],p[k+1] = p[k+1],p[k]
    mm = [mi[tuple(sorted(tuple(sorted((p[u],p[v]))) for u,v in h))] for h in M]
    S.append([fi[tuple(sorted(mm[m] for m in f))] for f in F])

def orbit(x, images):
    seen, todo = {x}, [x]
    while todo:
        for y in images(todo.pop()):
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen

roots = {}
for r in range(len(F)):
    if r not in roots:
        for j in orbit(r, lambda i: (s[i] for s in S)):
            roots[j] = r
sizes = Counter(roots.values())
Y = range(9)

def make_masks(t):
    ids, slots = {}, []
    for i in Y:
        v = [k for k in Y if k != i]
        mm = []
        for h in M:
            q = [(v[a],v[b]) for a,b in h]
            mm.append(sum(1 << ids.setdefault(r,len(ids)) for r in combinations(q,t)))
        slots.append([reduce(or_, (mm[m] for m in f)) for f in F])
    return len(ids),slots

n2,P = make_masks(2)
n3,T = make_masks(3)
assert (n2,n3) == (378,1260)
normalized = []
for r in sorted(sizes):
    forbid = P[0][r]
    dom = [[f for f,b in enumerate(ps) if not b & forbid] for ps in P[1:]]
    levels = [0]*9
    def visit(a, used):
        i = len(a)
        levels[i-1] += 1
        if i == 9:
            assert used.bit_count() == 378
            normalized.append(a)
            return
        for f in dom[i-1]:
            b = P[i][f]
            if not used & b:
                visit(a+(f,), used | b)
    visit((r,), forbid)
    print("first root, orbit size, surviving prefixes of lengths 1..9:",
          r,sizes[r],levels,flush=True)

def images9(x):
    for k in range(8):
        y = list(x)
        y[k],y[k+1] = x[k+1],x[k]
        for i in Y:
            if i != k and i != k+1:
                y[i] = S[k-(i<k)][x[i]]
        yield tuple(y)

seen = set()
classes = []
normset = set(normalized)
for a in sorted(normset):
    if a not in seen:
        o = orbit(a, images9)
        assert not (o & seen)
        seen.update(o)
        classes.append((a,len(o),len(o & normset)))
assert len(seen) == sum(sizes[a[0]] for a in normalized)
print("S9 orbits on labeled first designs; total:", len(classes),len(seen),flush=True)

for a,size,norm in classes:
    used = reduce(or_, (T[i][f] for i,f in enumerate(a)))
    assert used.bit_count() == 252
    D = [[f for f,b in enumerate(bs) if not b & used] for bs in T]
    d = [len(z) for z in D]
    print("representative",a,"orbit",size,"normalized members",norm,
          "second-slot domain sizes",d,flush=True)
    if 0 in d:
        print("certificate: impossible second slot",d.index(0),flush=True)
    else:
        pairs = {}
        for i,j in combinations(Y,2):
            pairs[i,j] = sum(not (P[i][f] & P[j][g]) for f in D[i] for g in D[j])
        key = min(pairs,key=pairs.get)
        print("certificate: second slots",key,"compatible ordered choices",pairs[key],
              "histogram over all 36 slot pairs",sorted(Counter(pairs.values()).items()),
              flush=True)
        assert pairs[key] == 0
```
