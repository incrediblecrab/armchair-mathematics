```python
import gzip
import json
import tempfile
import time
from collections import Counter
from pathlib import Path
import networkx as nx

census = json.loads(Path("chow3sum-ts50e48p.json").read_text())
start = time.monotonic()

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def rank(cols):
    piv = {}
    for y in cols:
        while y and y.bit_length() in piv:
            y ^= piv[y.bit_length()]
        if y:
            piv[y.bit_length()] = y
    return len(piv)

def full_lattice(es, role):
    n = 1 + max(max(e) for e in es)
    if role == "G":
        cols = [((1 << u) ^ (1 << v)) >> 1 for u,v in es]
    else:
        g = nx.Graph()
        g.add_edges_from(es)
        ix = {e:i for i,e in enumerate(es)}
        cols = [0]*len(es)
        for k, cyc in enumerate(nx.cycle_basis(g)):
            for u,v in zip(cyc,cyc[1:]+cyc[:1]):
                cols[ix[tuple(sorted((u,v)))]] |= 1 << k
    d = rank(cols)
    assert d == max(cols).bit_length()
    assert d == (n-1 if role == "G" else len(es)-n+1)
    assert 0 not in cols and len(set(cols)) == len(cols)
    ground = (1 << len(es))-1
    # Every flat is the intersection with the columns of an intersection
    # of ambient linear hyperplanes.
    flats = {ground}
    for h in range(1,1 << d):
        k = sum(1 << i for i,c in enumerate(cols) if (h & c).bit_count()%2 == 0)
        flats.update([f & k for f in flats])
    F = sorted(flats, key=lambda f:(f.bit_count(),f))
    R = [rank(cols[j] for j in bits(f)) for f in F]
    ub = (1 << len(F))-1
    contains = [sum(1 << i for i,f in enumerate(F) if f >> j & 1)
                for j in range(len(es))]
    supers = []
    join = []
    for i,f in enumerate(F):
        s = ub
        for j in bits(f):
            s &= contains[j]
        assert s & -s == 1 << i
        supers.append(tuple(bits(s ^ (1 << i))))
        row = []
        for c in contains:
            k = s & c
            row.append(F[(k & -k).bit_length()-1])
        join.append(row)
    return cols,F,R,supers,join

def profile(lattice, tri):
    cols,F,R,supers,join = lattice
    assert cols[tri[0]] ^ cols[tri[1]] ^ cols[tri[2]] == 0
    m = sum(1 << j for j in tri)
    # Of the full flats with the same unmarked trace, its linear
    # closure is the unique smallest one, encountered first here.
    trace = set()
    retained = []
    for i,f in enumerate(F):
        t = f & ~m
        if t not in trace:
            trace.add(t)
            retained.append(i)
    assert retained[0] == 0 and R[retained[-1]] == max(R)
    ids = [-1]*len(F)
    key_id = {}
    rows = []
    for i in reversed(retained):
        f = F[i]
        meet = sum(1 << k for k,j in enumerate(tri) if f >> j & 1)
        assert meet in (0,1,2,4,7)
        # bad records those boundary points whose addition would force
        # an additional UNMARKED column into this flat. Over F2 the
        # boundary plane is the union of its three point subspaces.
        bad = sum(1 << k for k,j in enumerate(tri) if join[i][j] & ~f & ~m)
        above = Counter(ids[a] for a in supers[i])
        above.pop(-1,None)
        key = (R[i],meet,bad,tuple(sorted(above.items())))
        q = key_id.get(key)
        if q is None:
            q = key_id[key] = len(rows)
            rows.append(key)
        ids[i] = q
    assert ids[0] == len(rows)-1 and rows[0][0] == max(R)
    return rows, len(retained)

# Store the exact upper-interval multiplicities once per marked piece.
# For flats a,b of the deleted pieces, the paired trace is closed iff
# bad(a) & meet(b) == bad(b) & meet(a) == 0 after aligning the markings.
with tempfile.NamedTemporaryFile(prefix="chow3profiles-",suffix=".jsonl.gz",
                                 dir=".",delete=False) as tmp:
    path = tmp.name
with gzip.open(path,"wt",compresslevel=2) as fp:
    for n in ("10","12"):
        for role in ("G","J"):
            flat_counts, type_counts = [], []
            for gi,g in enumerate(census[n][role]):
                lat = full_lattice([tuple(e) for e in g["edges"]],role)
                for mi,(tri,_,_) in enumerate(g["marked"]):
                    rows,nf = profile(lat,tri)
                    fp.write(json.dumps([n,role,gi,mi,rows],separators=(",",":"))+"\n")
                    flat_counts.append(nf)
                    type_counts.append(len(rows))
            print(n,role,"marks",len(flat_counts),"deleted flats min/max",
                  (min(flat_counts),max(flat_counts)),"upper types min/max",
                  (min(type_counts),max(type_counts)), "elapsed",
                  round(time.monotonic()-start,1),flush=True)
print("profiles",path,"bytes",Path(path).stat().st_size)
```
