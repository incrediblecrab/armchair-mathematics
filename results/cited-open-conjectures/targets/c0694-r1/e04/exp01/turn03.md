```python
from itertools import combinations
from functools import reduce
from operator import or_
from collections import Counter

# Compare complete K10 designs directly. Two K12 slices through ab and ac
# cannot both cover the same triple on the nine vertices outside {a,b,c}.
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
    e = (left & -left).bit_length() - 1
    for i in through[e]:
        if em[i] & left == em[i]:
            yield from factor(left ^ em[i], chosen + (i,))

F = sorted(factor((1 << 28)-1))
fi = {f:i for i,f in enumerate(F)}
assert len(M) == 105 and len(fi) == len(F) == 6240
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
        v = tuple(k for k in Y if k != i)
        mm = []
        for h in M:
            q = tuple((v[a],v[b]) for a,b in h)
            mm.append(sum(1 << ids.setdefault(r,len(ids)) for r in combinations(q,t)))
        slots.append([reduce(or_, (mm[m] for m in f)) for f in F])
    return len(ids),slots

n2,P = make_masks(2)
n3,T = make_masks(3)
assert (n2,n3) == (378,1260)
normalized = set()
for r in sorted(sizes):
    forbid = P[0][r]
    dom = [[f for f,b in enumerate(ps) if not b & forbid] for ps in P[1:]]
    counts = [0]*9
    def visit(a, used):
        i = len(a)
        counts[i-1] += 1
        if i == 9:
            assert used == (1 << n2)-1
            normalized.add(a)
            return
        for f in dom[i-1]:
            b = P[i][f]
            if not used & b:
                visit(a+(f,), used | b)
    visit((r,), forbid)
    print("root, orbit size, surviving prefixes:",r,sizes[r],counts,flush=True)

def images9(x):
    for k in range(8):
        y = list(x)
        y[k],y[k+1] = x[k+1],x[k]
        for i in Y:
            if i != k and i != k+1:
                y[i] = S[k-(i<k)][x[i]]
        yield tuple(y)

def mask(slots,a):
    return reduce(or_, (slots[i][a[i]] for i in Y))

seen, classes = set(), []
for a in sorted(normalized):
    if a in seen:
        continue
    o = orbit(a, images9)
    assert not (o & seen)
    seen.update(o)
    masks = []
    for b in sorted(o):
        assert mask(P,b) == (1 << n2)-1
        t = mask(T,b)
        assert t.bit_count() == 252
        masks.append(t)
    classes.append((a,mask(T,a),masks))
    print("design orbit",len(classes)-1,"representative",a,"size",len(o),
          "normalized members",len(o & normalized),flush=True)

assert len(seen) == sum(sizes[a[0]] for a in normalized)
print("exhaustive labeled census:",len(seen),flush=True)

total = Counter()
cell = {}
for i,(a,t,oi) in enumerate(classes):
    for j,(b,u,oj) in enumerate(classes):
        h = Counter((t & v).bit_count() for v in oj)
        cell[i,j] = h
        assert sum(h.values()) == len(oj)
        for k,m in h.items():
            total[k] += len(oi)*m
        print("orbit pair",i,j,"min shared triples",min(h),
              "attained",h[min(h)],"of",len(oj),"disjoint",h[0],flush=True)

for (i,j),h in cell.items():
    g = cell[j,i]
    assert all(len(classes[i][2])*h[k] == len(classes[j][2])*g[k]
               for k in h.keys() | g.keys())
assert sum(total.values()) == len(seen)**2
print("all ordered labeled pairs",sum(total.values()),"disjoint",total[0],
      "minimum shared triples",min(total),"pairs at minimum",total[min(total)])
```
