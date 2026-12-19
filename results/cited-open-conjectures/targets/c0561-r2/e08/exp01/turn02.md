```python
from collections import Counter
from itertools import combinations
from math import comb
from tempfile import NamedTemporaryFile
from zipfile import ZipFile, ZIP_DEFLATED
import json
from pysat.card import CardEnc, EncType

X = range(256)
def proper(a, b):
    return a != b and a & b == a
def layer(n, k):
    return [a for a in range(1 << n) if a.bit_count() == k]
def submasks(p):
    return [a for a in range(p + 1) if a & p == a]

# Materialize the exact feasibility instance. Each root adds one unit.
P4 = layer(8, 4)
triples = {(a,b,c) for b in X for a in X if proper(a,b)
           for c in X if proper(b,c)}
assert len(triples) == 4**8 - 2*3**8 + 2**8
clauses = [[-a-1, -b-1, -c-1] for a,b,c in sorted(triples)]
w = {(p,r): 257+j for j,(p,r) in enumerate(
    (p,r) for p in P4 for r in submasks(p))}
for p in P4:
    clauses.append([w[p,r] for r in submasks(p)])
    clauses.extend([[-w[p,a&p], -a-1] for a in X])
card = CardEnc.equals(lits=list(range(1,257)), bound=85,
                      top_id=max(w.values()), encoding=EncType.cardnetwrk)
clauses.extend(card.clauses)
units = {r: w[15,r] for r in (0,1,3)}

# Shared lemma certificate: three-face equality forces a complete
# seven-point layer from any swap pair. Store every individual inference.
elementary = []
for m in X:
    f = [a for a in range(8) if m >> a & 1]
    if any(proper(a,b) for a in f for b in f):
        continue
    h = sum(len({a & (1<<i) for a in f}) == 2 for i in range(3))
    slack = 3*bool(f) + 2*h - 3*len(f)
    assert slack >= 0
    assert (slack == 0) == (len(f) <= 1 or f in (layer(3,1), layer(3,2)))
    if not slack:
        elementary.append(m)
S = lambda n,d: sum(comb(n,k) for k in range(d+1))
assert (S(7,3), S(4,2) + 2*S(4,1)) == (64,21)
assert 21*8 > 128

closure = {}
for k in range(1,7):
    L = set(layer(7,k))
    a = (1<<k)-1
    seed = [a, a ^ (1<<(k-1)) ^ (1<<k)]
    known = set(seed)
    steps = []
    while known != L:
        before = len(known)
        for p in layer(7,3):
            for c in sorted(L-known):
                same = sorted(x for x in known if (x^c) & ~p == 0)
                if len(same) >= 2:
                    u,v = same[:2]
                    assert len({x&p for x in (u,v,c)}) == 3
                    assert (c&p).bit_count() in (1,2)
                    steps.append([p,u,v,c])
                    known.add(c)
        assert len(known) > before
    assert all(any(proper(z,x) or proper(x,z) for x in L)
               for z in range(128) if z not in L)
    closure[k] = {"seed":seed, "steps":steps, "size":len(L)}
assert [k for k in closure if closure[k]["size"] == 21] == [2,5]

# Root-specific refutations. Under orientation k at i, every k-set
# avoiding i and its extension by i are forced.
def forced(i,k):
    lo = [a for a in layer(8,k) if not a & (1<<i)]
    return set(lo) | {a | (1<<i) for a in lo}

roots = {}
for r in units:
    leaves = []
    for i in (range(8) if r == 0 else [3]):
        for k in ((2,) if r == 0 else (2,5)):
            a = min(x for x in forced(i,k) if (x&15) == r)
            leaves.append([i,k,a])
    roots[r] = {"root_unit":units[r], "forced_trace_conflicts":leaves}
    print("root", r, "conflicts (zero-based coordinate, orientation, member mask):", leaves)

# Only the empty-trace root has a surviving orientation branch: all high.
F = set().union(*(forced(i,5) for i in range(8)))
assert F == set(layer(8,5) + layer(8,6)) and len(F) == 84
blocked = {}
for x in sorted(set(X)-F):
    if x.bit_count() < 5:
        b = min(y for y in layer(8,5) if proper(x,y))
        c = min(y for y in layer(8,6) if proper(b,y))
        t = (x,b,c)
    else:
        b = min(y for y in layer(8,6) if proper(y,x))
        a = min(y for y in layer(8,5) if proper(y,b))
        t = (a,b,x)
    assert t in triples and set(t)-{x} <= F
    blocked[x] = t
assert len(blocked) == 172
roots[0]["all_high_blocked"] = blocked

for G, expected in [(F,lambda p:0), ({255^x for x in F},lambda p:p)]:
    miss = {p: sorted(set(submasks(p)) - {x&p for x in G}) for p in P4}
    assert all(miss[p] == [expected(p)] for p in P4)
    h = Counter(p.bit_count() for p in X if len({x&p for x in G}) == 1<<p.bit_count())
    assert max(h) == 3 and not any(a in G and b in G and c in G for a,b,c in triples)
    print("sharp example ranks", sorted({x.bit_count() for x in G}),
          "size", len(G), "shattered counts", sorted(h.items()),
          "four-probes with certified missing trace", len(miss))

cert = {"mask_convention":"bit i denotes coordinate i+1; member variable is mask+1",
        "zero_slack_three_face_masks":elementary, "swap_closures":closure,
        "roots":roots}
with NamedTemporaryFile(prefix="eight-tag-cert-", suffix=".zip", dir=".", delete=False) as f:
    path = f.name
with ZipFile(path,"w",compression=ZIP_DEFLATED) as z:
    common = "".join(" ".join(map(str,c))+" 0\n" for c in clauses)
    for r,u in units.items():
        z.writestr(f"root-{r}.cnf",
                   f"p cnf {card.nv} {len(clauses)+1}\n{common}{u} 0\n")
    z.writestr("combinatorial-certificate.json", json.dumps(cert,separators=(",",":")))
print("retained combinatorial proofs and exact CNFs:", path)
print("strict triples",len(triples),"four-probes",len(P4),"missing-trace selectors",len(w),
      "all-high blocked additions",len(blocked))

f = {i:6-i.bit_count() for i in X if i.bit_count() <= 6}
bands = [sum(j<=k<=7-j for k in f.values()) for j in range(4)]
assert bands == [247,219,162,84]
print("attaining uniform six-layer: band counts",bands,
      "expanded size",sum(comb(7,k) for k in f.values()),
      "weighted upper bound",sum(x*y for x,y in zip(bands,[1,6,14,14])))
```
