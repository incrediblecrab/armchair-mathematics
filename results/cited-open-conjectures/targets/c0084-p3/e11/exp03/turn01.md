```python
from collections import Counter, defaultdict, deque
from functools import cache
from itertools import permutations, product

O = (0, 0, 0)
B = (3, 2, 1)  # 8 times an interior point of the fundamental alcove
S = range(4)

def simple(i, p):
    a, b, c = p
    return ((1-b, 1-a, c), (b, a, c), (a, c, b), (a, b, -c))[i]

def orbit(p):
    return sorted({tuple(s*x for s, x in zip(signs, u))
                   for u in permutations(p) for signs in product((-1, 1), repeat=3)})

roots = [(1,0,0), (0,1,0), (0,0,1), (1,-1,0), (1,1,0),
         (1,0,-1), (1,0,1), (0,1,-1), (0,1,1)]
cor = [tuple((2 if i < 3 else 1)*x for x in a) for i,a in enumerate(roots)]
def dot(p, a):
    return sum(x*y for x,y in zip(p,a))
def shift(p, j, c):
    return tuple(x+j*y for x,y in zip(p,c))
def finite(i,p):
    return shift(p, -dot(p,roots[i]), cor[i])

orientations = orbit(B)
neg = {u: tuple(int(dot(u,a)<0) for a in roots) for u in orientations}

@cache
def heights(p):
    return tuple(dot(p,a) for a in roots)
@cache
def length(p,u):
    # Number of integral root hyperplanes separating B/8 from p+u/8.
    return sum(abs(h-n) for h,n in zip(heights(p),neg[u]))
@cache
def maximal(p):
    L,u = max((length(p,u),u) for u in orientations)
    assert sum(length(p,b)==L for b in orientations)==1
    return L,u

seeds = [(5,4,3), (6,4,2)]
targets = set().union(*(orbit(s) for s in seeds))
parent = {O: None}
depth = {O: 0}
todo = deque([O])
while not targets.issubset(parent):
    p = todo.popleft()
    for i in S:
        q = simple(i,p)
        if q not in parent:
            parent[q] = p,i
            depth[q] = depth[p]+1
            todo.append(q)

@cache
def ideal(p):
    # Project subwords of a shortest word taking 0 to p. Appending w_J
    # on the right fills each coset without changing this projection.
    if p == O:
        return frozenset([O])
    b,i = parent[p]
    A = ideal(b)
    return A.union(simple(i,q) for q in A)

@cache
def linekey(i,p):
    c = cor[i]
    j = next(j for j in range(3) if c[j])
    return shift(p,-(p[j]//c[j]),c)
@cache
def regular(p):
    return all(heights(p))
@cache
def reflected_orientation(i,u):
    return finite(i,u)

def word(p):
    letters = []
    while p != O:
        p,i = parent[p]
        letters.append(str(i))
    return ''.join(letters) or 'e'  # product acting rightmost first

for seed in seeds:
    C = Counter()
    hist = defaultdict(Counter)
    examples = {}
    def keep(kind,key,data):
        if kind not in examples or key < examples[kind][0]:
            examples[kind] = key,data
    vs = orbit(seed)
    topL = max(maximal(v)[0] for v in vs)
    assert sum(maximal(v)[0]==topL for v in vs)==1
    for v in vs:
        L,U = maximal(v)
        if L == topL:
            print("omitted double-coset maximum",v,L)
            continue
        A = ideal(v)
        assert all(maximal(p)[0]==depth[p]+9 for p in A)
        lines = [defaultdict(list) for _ in roots]
        for p in A:
            for i,D in enumerate(lines):
                D[linekey(i,p)].append(p)
        def counts(p):
            return tuple(len(D[linekey(i,p)])-1 for i,D in enumerate(lines))
        d = {p:9+sum(counts(p)) for p in A}
        assert min(d.values())==d[v]==L
        pos = sorted(q for q in A if d[q]>L)
        below_pos = set()
        for q in pos:
            below_pos.update(ideal(q))
        C['tops'] += 1
        C['maximal_pairs'] += len(A)
        for p in sorted(A):
            if d[p]!=L:
                continue
            lx,u = maximal(p)
            C['zero'] += 1
            C['regular_zero'] += int(regular(p))
            dec = p in below_pos
            C['decisive'] += int(dec)
            eligible, same, lost = [], [], []
            up = nsame = nsamepos = 0
            for i,D in enumerate(lines):
                c = cor[i]
                j = next(j for j in range(3) if c[j])
                ru = reflected_orientation(i,u)
                for q in D[linekey(i,p)]:
                    if q==p:
                        continue
                    lz = length(q,ru)
                    gain = lz-lx
                    assert gain%2
                    sc = regular(p) and regular(q) and maximal(q)[1]==u
                    nsamepos += int(sc and d[q]>L)
                    if gain<0:
                        continue
                    up += 1
                    k = heights(p)[i]+(q[j]-p[j])//c[j]
                    entry = (i,k,q,gain,d[q])
                    if ru==maximal(q)[1]:
                        eligible.append(entry)
                    if sc:
                        nsame += 1
                        assert ru!=maximal(q)[1]
                        if d[q]>L:
                            same.append(entry)
                            if finite(i,q) not in A:
                                lost.append(entry)
            assert up+lx==d[p]
            det = sorted(e for e in eligible if e[-1]>L)
            assert not (det or same) or dec
            C['same_up_starts'] += bool(nsame)
            C['same_up_edges'] += nsame
            C['same_pos_edges_either_direction'] += nsamepos
            C['same_up_pos_starts'] += bool(same)
            C['same_up_pos_edges'] += len(same)
            C['missing_mirror_starts'] += bool(lost)
            C['missing_mirror_edges'] += len(lost)
            if dec:
                hist['detectors_per_decisive_start'][len(det)] += 1
            if same:
                hist['detectors_per_same_positive_start'][len(det)] += 1
            if lost:
                hist['detectors_per_missing_mirror_start'][len(det)] += 1
                for e in lost:
                    hist['detectors_on_witness_line_vs_elsewhere'][
                        (sum(f[0]==e[0] for f in det),sum(f[0]!=e[0] for f in det))] += 1
            if dec and not det:
                C['failures'] += 1
            if (dec and not det) or same or (dec and 'decisive' not in examples):
                z = min(lost or same) if same else None
                q = z[2] if z else next(q for q in pos if p in ideal(q))
                data = dict(v=v,minword_v=word(v),L=L,interval_cosets=len(A),
                            p=p,minword_p=word(p),lx=lx,u8=u,degree=d[p],
                            line_counts=counts(p),witness_edge=z,witness_point=q,
                            witness_minword=word(q),witness_degree=d[q],
                            witness_line_counts=counts(q),
                            mirror=(finite(z[0],q) if z else None),
                            mirror_admitted=(finite(z[0],q) in A if z else None),
                            eligible=sorted(eligible),detectors=det)
                key = (len(det),L,lx,v,p)
                for kind,flag in [('failure',dec and not det),('missing',bool(lost)),
                                  ('same',bool(same)),('decisive',dec)]:
                    if flag:
                        keep(kind,key,data)
    print("SEED",seed,"COUNTS",dict(sorted(C.items())))
    print("HISTOGRAMS",{k:sorted(h.items()) for k,h in hist.items()})
    for kind in ('failure','missing','same','decisive'):
        if kind in examples:
            print("EXAMPLE",kind,examples[kind][1])
            break
print("Root indices 0..8:",roots,"; edge tuples=(root index,wall level,point,length gain,full degree)")
```
