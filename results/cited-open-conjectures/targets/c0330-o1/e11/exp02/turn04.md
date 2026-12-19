```python
# Standalone: generate, close, reopen, regenerate, and audit the archive in one run.
# No file from an earlier turn is needed.
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path
from tempfile import mkdtemp
from zipfile import ZipFile, ZIP_DEFLATED
import json
from pysat.solvers import Glucose4, Minisat22

def pairs(V):
    return combinations(V, 2)

def layout(K):
    s, d, bit, *counts = K
    R = tuple(range(1, d + 1))
    B = tuple(range(d + 1, d + s + 3))
    J = {(B[0], B[1])} if bit else set()
    types = (i for i, count in enumerate(counts) for _ in range(count))
    for v, mask in zip(B[2:], types, strict=True):
        J.update((B[i], v) for i in range(2) if mask & (1 << i))
    return R, B, J

def census():
    keys, reasons = [], Counter()
    ordered = 0
    for s in range(4, 9):
        for d in range(1, 9):
            for bit in range(2):
                for a in range(s + 1):
                    for b in range(s - a + 1):
                        for c in range(b, s - a - b + 1):
                            K = s, d, bit, a, b, c, s-a-b-c
                            ordered += 1 + (b != c)
                            _, B, J = layout(K)
                            deg = [sum(v in e for e in J) for v in B]
                            if max(deg) == len(J):
                                reasons["cover<=1"] += 1
                            elif max(deg) > d:
                                reasons["degree>d"] += 1
                            elif min(deg) == 0:
                                reasons["isolated column"] += 1
                            else:
                                reasons["retained"] += 1
                                keys.append(K)
    assert ordered == 7360 and sum(reasons.values()) == 4336
    assert reasons == {"cover<=1":600, "degree>d":1832,
                       "isolated column":1445, "retained":459}
    return keys

def simplify(ls):
    ls = set(ls)
    if 1 in ls or any(-l in ls for l in ls):
        return None
    return tuple(sorted(ls - {-1}))

class Formula:
    def __init__(self):
        self.nv, self.cs, self.blocks = 1, [(1,)], []
    def new(self):
        self.nv += 1
        return self.nv
    def emit(self, *ls):
        c = simplify(ls)
        if c is not None:
            self.cs.append(c)
    def bound(self, guard, k, ls):
        start, first = len(self.cs), self.nv
        self.encode(guard, k, ls)
        self.blocks.append((start, len(self.cs), first, self.nv, guard, k, tuple(ls)))
    def encode(self, guard, k, ls):
        k -= ls.count(1)
        ls = [l for l in ls if abs(l) != 1]
        N = len(ls)
        if k <= 0:
            return
        if k > N:
            self.emit(-guard)
            return
        inv = k > N-k+1
        if inv:
            ls, k = [-l for l in ls], N-k+1
        prev = {}
        for i, l in enumerate(ls, 1):
            cur = {}
            for j in range(max(1, k-N+i), min(i, k)+1):
                a, b = prev.get(j, -1), 1 if j == 1 else prev[j-1]
                if i == 1:
                    z = l
                else:
                    z = self.new()
                    self.emit(-z,a,b)
                    self.emit(-z,a,l)
                    self.emit(z,-a)
                    self.emit(z,-b,-l)
                cur[j] = z
            prev = cur
        self.emit(-guard, -prev[k] if inv else prev[k])

def build(K):
    s, d, *_ = K
    R, B, J = layout(K)
    V = range(s+d+3)
    g, X, marks = Formula(), {}, {}
    possible = set().union(*(p for p in pairs(B) if all(set(p) & set(e) for e in J)))
    for u,v in pairs(V):
        if u == 0:
            l = 1 if v in R else -1
        elif u in B:
            l = 1 if (u,v) in J else -1
        elif v in B and v not in possible:
            l = -1
        else:
            l = g.new()
        X[u,v] = l
    def x(i,j):
        return X[min(i,j), max(i,j)]
    for v in V:
        inc = [x(v,u) for u in V if u != v]
        g.bound(1, 1, inc)
        g.bound(1, len(inc)-d, [-l for l in inc])
    g.bound(1, comb(d+2,2)+1, list(X.values()))
    for (u,v), l in X.items():
        if l == -1:
            continue
        W = {}
        for w in V:
            if w not in (u,v) and x(u,w) != 1 and x(v,w) != 1:
                z = W[w] = g.new()
                g.emit(-z,-x(u,w))
                g.emit(-z,-x(v,w))
        for i,j in pairs(W):
            g.emit(-W[i],-W[j],-x(i,j))
        g.bound(l, s, list(W.values()))
        marks[u,v] = W
    return g, X, marks

def dimacs(g):
    return (f"p cnf {g.nv} {len(g.cs)}\n" +
            "".join(" ".join(map(str,c))+(" " if c else "")+"0\n" for c in g.cs)).encode("ascii")

def parse(blob):
    header, *lines = blob.splitlines()
    p, cnf, nv, nc = header.split()
    nv = int(nv)
    assert (p,cnf) == (b"p",b"cnf") and len(lines) == int(nc)
    cs = []
    for line in lines:
        *c, end = map(int,line.split())
        assert end == 0 and all(0 < abs(l) <= nv for l in c)
        cs.append(tuple(c))
    return nv, cs

# Independent clause interpretation. Here +/-1 are the signed constant, backed
# by DIMACS unit (1,). No other assignment to variable 1 is allowed.
def reference_clause(*ls):
    out = set()
    for l in ls:
        if l == 1 or -l in out:
            return None
        if l != -1:
            out.add(l)
    return tuple(sorted(out))

ALL = (1 << 16) - 1
A, B, L, Z = [sum(1 << v for v in range(16) if v & (1 << i)) for i in range(4)]

def check_counter(cs, block):
    start, stop, first, last, guard, k, inputs = block
    need = k - sum(l == 1 for l in inputs)
    live = tuple(l for l in inputs if abs(l) != 1)
    assert len({abs(l) for l in live}) == len(live)
    N = len(live)
    if need <= 0 or need > N:
        c = None if need <= 0 else reference_clause(-guard)
        assert cs[start:stop] == ([] if c is None else [c]) and first == last
        return
    inv = N-need+1 < need
    if inv:
        live = tuple(-l for l in live)
    k = min(need, N-need+1)

    # Work backwards from the demanded threshold to find exactly which
    # prefix counts must exist, independently of the generator's loop bounds.
    levels = {N: {k}}
    for i in range(N, 1, -1):
        levels[i-1] = {q for j in levels[i] for q in (j-1,j) if 1 <= q < i}
    assert levels[1] == {1}
    prev, pos, z = {1:live[0]}, start, first
    for i in range(2, N+1):
        cur = {}
        for j in sorted(levels[i]):
            z += 1
            cur[j] = z
            a = -1 if j == i else prev[j]
            b = 1 if j == 1 else prev[j-1]
            l = live[i-1]
            truth = {1:ALL, -1:0}
            for w,mask in ((a,A),(b,B),(l,L),(z,Z)):
                if abs(w) != 1:
                    assert w not in truth
                    truth[w], truth[-w] = mask, ALL ^ mask
            wanted = ALL ^ (Z ^ (truth[a] | (truth[b] & truth[l])))
            actual = ALL
            while pos < stop-1 and cs[pos] and max(map(abs,cs[pos])) == z:
                m = 0
                for w in cs[pos]:
                    m |= truth[w]
                actual &= m
                pos += 1
            assert actual == wanted, ("prefix gate",i,j,z)
        prev = cur
    assert z == last
    c = reference_clause(-guard, -prev[k] if inv else prev[k])
    assert cs[pos:stop] == ([] if c is None else [c])

def check_semantics(K, g, X, marks, nv, cs, stats):
    s,d,bit,*counts = K
    V = range(s+d+3)
    P = tuple(pairs(V))
    cols = list(V)[d+1:]
    left,right = cols[:2]
    J = {(left,right)} if bit else set()
    for z,mask in zip(cols[2:], (i for i,c in enumerate(counts) for _ in range(c)), strict=True):
        if mask & 1:
            J.add((left,z))
        if mask & 2:
            J.add((right,z))
    # Enumerate literal independent s-sets, not two-covers or row masks.
    I = [set(C) for C in combinations(cols,s)
         if all(u not in C or v not in C for u,v in J)]
    assert I
    compulsory = set.intersection(*I)
    ids = {1}
    def fresh(v):
        assert v > 1 and v not in ids
        ids.add(v)
    assert set(X) == set(P)
    for (u,v),l in X.items():
        fixed = ((1 if v <= d else -1) if u == 0 else
                 (1 if (u,v) in J else -1) if u in cols else
                 -1 if v in compulsory else None)
        if fixed is None:
            fresh(l)
        else:
            assert l == fixed
    expected = Counter()
    def expect(guard,k,ls):
        expected[guard,k,tuple(sorted(ls))] += 1
    for v in V:
        incident = [X[e] for e in P if v in e]
        expect(1,1,incident)
        expect(1,len(V)-1-d,(-l for l in incident))
    expect(1,1+(d+1)*(d+2)//2,X.values())

    # If e is present, mark its chosen s-set; if absent, mark nothing.
    # Inspect EVERY other pair on the selected set plus the two endpoints.
    assert set(marks) == {e for e in P if X[e] != -1}
    base = set()
    for e,W in marks.items():
        assert set(W) == {w for w in V if w not in e and
                          all(X[tuple(sorted((w,u)))] != 1 for u in e)}
        for z in W.values():
            fresh(z)
        expect(X[e],s,W.values())
        on = {w:1 if w in e else W.get(w,-1) for w in V}
        for u,v in P:
            if (u,v) != e:
                c = reference_clause(-on[u],-on[v],-X[u,v])
                if c is not None:
                    base.add(c)
    assert Counter((guard,k,tuple(sorted(ls))) for _,_,_,_,guard,k,ls in g.blocks) == expected

    # Partition the actual serialized clauses and all DIMACS IDs. Thus an
    # unrecorded restriction cannot hide between verified witness or count gates.
    assert cs[0] == (1,)
    outside, prev = set(), 1
    for block in g.blocks:
        start,stop,first,last = block[:4]
        assert prev <= start <= stop <= len(cs)
        outside.update(cs[prev:start])
        prev = stop
        for z in range(first+1,last+1):
            fresh(z)
        check_counter(cs,block)
        stats["prefix gates"] += last-first
    outside.update(cs[prev:])
    assert outside == base and ids == set(range(1,nv+1))
    stats.update({"shards":1,"marked edges":len(marks),"mark variables":sum(map(len,marks.values())),
                  "counter calls":len(g.blocks),"DIMACS clauses":len(cs)})

def prove(cs):
    with Glucose4(bootstrap_with=cs,with_proof=True) as solver:
        assert solver.solve() is False
        lines = []
        for line in solver.get_proof() or []:
            if not line.startswith("d "):
                lines.append(line.strip())
                if lines[-1] == "0":
                    break
        if not lines or lines[-1] != "0":
            lines.append("0")  # Accepted only if the independent checker derives it.
    return ("\n".join(lines)+"\n").encode("ascii")

def check_rup(nv, cs, proof):
    lines = proof.splitlines()
    assert lines and lines[-1] == b"0"
    with Minisat22() as bcp:
        ok = True
        for c in cs:
            if ok:
                ok = bcp.add_clause(c,no_return=False)
        for i,line in enumerate(lines):
            *c,end = map(int,line.split())
            assert end == 0 and all(0 < abs(l) <= nv for l in c)
            assert c or i+1 == len(lines)
            if ok:
                consistent,_ = bcp.propagate(assumptions=[-l for l in c])
                assert not consistent, ("non-RUP",i,c)
                ok = bcp.add_clause(c,no_return=False)
    return len(lines)

def name(K):
    return "-".join(map(str,K))

def record(K,nv,nc,cnf,proof,nsteps):
    return dict(key=list(K),vars=nv,clauses=nc,additions=nsteps,
                cnf=sha256(cnf).hexdigest(),rup=sha256(proof).hexdigest())

def generate(path):
    rows = []
    with ZipFile(path,"x",compression=ZIP_DEFLATED,compresslevel=1) as archive:
        for K in census():
            g,_,_ = build(K)
            blob, proof = dimacs(g), prove(g.cs)
            archive.writestr(name(K)+".cnf",blob)
            archive.writestr(name(K)+".rup",proof)
            rows.append(record(K,g.nv,len(g.cs),blob,proof,len(proof.splitlines())))
        archive.writestr("manifest.jsonl","".join(json.dumps(r,sort_keys=True,separators=(",",":"))+"\n"
                                                 for r in rows))

def verify(path):
    stats = Counter()
    with ZipFile(path) as archive:
        keys = census()
        manifest = archive.read("manifest.jsonl")
        rows = [json.loads(l) for l in manifest.splitlines()]
        assert [r["key"] for r in rows] == list(map(list,keys))
        assert len(archive.namelist()) == len(set(archive.namelist())) == 2*len(keys)+1
        for K,r in zip(keys,rows,strict=True):
            blob = archive.read(name(K)+".cnf")
            proof = archive.read(name(K)+".rup")
            g,X,marks = build(K)
            assert blob == dimacs(g)
            nv,cs = parse(blob)
            check_semantics(K,g,X,marks,nv,cs,stats)
            steps = check_rup(nv,cs,proof)
            assert r == record(K,nv,len(cs),blob,proof,steps)
            stats["RUP additions"] += steps
        digest = sha256(manifest).hexdigest()
    print("Independently audited:", dict(stats))
    print("Per-shard CNF/RUP manifest:", digest)
    print("Identical to turn 2 manifest:", digest == "c8e4c7764200f047d561a9ef67ff3fbca51ccd99ea542ef02d145fe19d993e4d")

path = Path(mkdtemp(prefix="marked_t2_audit_",dir=".")) / "certificates.zip"
generate(path)
verify(path)
print("Rebuildable archive:", path, "bytes:", path.stat().st_size)
```
