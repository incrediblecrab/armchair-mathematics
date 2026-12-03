```python
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb
from pathlib import Path
from tempfile import mkdtemp
import json

# Same two-projection hypothesis, using the explicit p=47 pair from the notes.
p, q, root = 47, 283, 64
assert pow(root, p, q) == 1 and root != 1
I = sorted({0} | {i*i % p for i in range(1, p)})
h = pow(2, -1, p)
fibres = defaultdict(list)
for i in I:
    fibres[min((i-h) % p, (h-i) % p)].append(i)
U = sorted((i,j) for F in fibres.values() for i in F for j in F)
index = {v:k for k,v in enumerate(U)}
assert Counter(map(len, fibres.values())) == {1:12, 2:6}

# Real coordinates are (2 sin(theta_i), 2 sin(theta_j), 2 cos(theta_i)),
# theta_i=2*pi*(i-h)/47. Multiplying the first two axes by sqrt(-1)
# lets us test parallelism in Z[zeta_47] without changing any incidences.
def add(a, b, sign=1):
    v = Counter(a)
    for k,c in b.items():
        v[k] += sign*c
    return {k:c for k,c in v.items() if c}

def coord(i, sign):
    return add({(i-h)%p:1}, {(h-i)%p:1}, sign)

Y = {i:coord(i,-1) for i in I}
T = {i:coord(i,1) for i in I}
P = [(Y[i],Y[j],T[i]) for i,j in U]
powers = [pow(root,k,q) for k in range(p)]

def mod_key(d):
    v = [sum(c*powers[k] for k,c in a.items()) % q for a in d]
    scale = pow(next(x for x in v if x), -1, q)
    return tuple(x*scale % q for x in v)

def zero_minor(a,b,c,d):
    v = [0]*p
    for A,B,s in [(a,b,1),(c,d,-1)]:
        for i,x in A.items():
            for j,y in B.items():
                v[(i+j)%p] += s*x*y
    # Degree <47 after cyclic reduction: zero at zeta iff a multiple of Phi_47.
    return all(x == v[0] for x in v)

def parallel(d,e):
    return all(zero_minor(d[i],e[j],d[j],e[i]) for i,j in [(0,1),(0,2),(1,2)])

# Different modular keys certify nonparallelism. Refine equal keys exactly.
buckets = defaultdict(list)
reps, edges = [], []
for i,j in combinations(range(len(U)),2):
    d = tuple(add(b,a,-1) for a,b in zip(P[i],P[j]))
    bucket = buckets[mod_key(d)]
    k = next((k for k in bucket if parallel(d,reps[k])), None)
    if k is None:
        k = len(reps)
        bucket.append(k)
        reps.append(d)
        edges.append([])
    edges[k].append((i,j))

classes = []
for E in edges:
    blocks = []
    for i,j in E:
        m = (1<<i) | (1<<j)
        keep = []
        for c in blocks:
            if c&m:
                m |= c
            else:
                keep.append(c)
        blocks = keep + [m]
    assert sum(comb(c.bit_count(),2) for c in blocks) == len(E)
    classes.append(blocks)

forced = [index[F[0],F[0]] for F in fibres.values() if len(F)==1]
off = [k for k,(i,j) in enumerate(U) if i!=j]
unique_edges = {E[0] for E in edges if len(E)==1}
witnesses = {k:[v for v in forced if tuple(sorted((k,v))) in unique_edges] for k in off}
print("ambient_points",len(U),"exact_secant_directions",len(edges),
      "ambient_singly_determined",len(unique_edges))
print("off_diagonal_to_forced_singleton_witnesses",
      [(U[k],len(v),U[v[0]] if v else None) for k,v in witnesses.items()])
print("common_forced_witnesses", [U[v] for v in forced if all(v in W for W in witnesses.values())])

options = []
for F in fibres.values():
    if len(F)==1:
        continue
    ids = [index[i,j] for i in F for j in F]
    opts = []
    for n in range(2,5):
        for s in combinations(ids,n):
            if {U[k][0] for k in s}==set(F)=={U[k][1] for k in s}:
                opts.append(sum(1<<k for k in s))
    assert len(opts)==7
    options.append(opts)

single_masks = [(1<<i)|(1<<j) for i,j in sorted(unique_edges)]
base = sum(1<<v for v in forced)
stages = Counter()
records = []
for choice in product(*options):
    m = base | sum(choice)
    size = m.bit_count()
    stages["all_supports"] += 1
    if size%2:
        continue
    stages["even_size"] += 1
    if any((m & e)==e for e in single_masks):
        continue
    stages["no_ambient_unique_pair"] += 1
    counts = [size-sum(max(0,(c&m).bit_count()-1) for c in C) for C in classes]
    if any(n%2 for n in counts):
        continue
    stages["line_all_even"] += 1
    support = [v for k,v in enumerate(U) if m>>k&1]
    lines = []
    for E,n in zip(edges,counts):
        if n<size:
            i,j = next((i,j) for i,j in E if m>>i&1 and m>>j&1)
            lines.append((U[i],U[j],n))
    r = dict(index_pairs=support,size=size,line_counts_by_representative_pair=lines)
    if all(i==j for i,j in support):
        # Both secants have dx=dy. For distinct directions their cross
        # product is nonzero and proportional to (1,-1,0).
        assert all(not add(Y[i],Y[j],-1) for i,j in support)
        r["plane_counts_by_normal_with_pair_multiplicity"] = [((1,-1,0),1,comb(len(lines),2))]
        stages["diagonal_rejected_by_one_plane"] += 1
    else:
        print("NEEDS_FULL_PLANE_TEST",support)
    records.append(r)
    print("survivor",support,"size",size,"secant_line_hist",dict(Counter(n for _,_,n in lines)),
          "plane_table",r.get("plane_counts_by_normal_with_pair_multiplicity"))

assert stages["all_supports"]==7**6 and stages["even_size"]==(7**6+1)//2
path = Path(mkdtemp(prefix="paley47-two-projections-"))/"certificates.json"
path.write_text(json.dumps(records))
print("stages",dict(stages),"exact_tables",path)
```
