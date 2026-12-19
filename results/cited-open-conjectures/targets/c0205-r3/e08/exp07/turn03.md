```python
import itertools as it
import time
from collections import Counter
import numpy as np
from pysat.solvers import Solver

start = time.monotonic()
F = [(0,0),(1,0),(1,1),(2,2),(3,2),(3,3),(4,4),(5,4),(6,5),(6,6)]
A = range(7)
V = range(14)
full = (1 << 14) - 1
q = np.arange(128, dtype=np.int16)
pc = np.array([i.bit_count() for i in range(1 << 14)], dtype=np.int16)
T = [i for i in range(128) if i.bit_count() == 3]
parts = [(t,z,127 ^ (t|z)) for z in range(128) if z.bit_count() <= 2
         for t in range(128) if not t & z]
P = np.array(parts, dtype=np.int16)

def unions(rows):
    a = [0]*128
    for i,r in enumerate(rows):
        for j in range(1 << i):
            a[(1 << i)|j] = a[j]|r
    return np.array(a, dtype=np.int16)

def local(finc):
    d = [4-m.bit_count() for m in finc]
    matched = pc[q[None,:] & np.array(T)[:,None]]
    required = 3*pc[q][None,:]-matched
    cross = pc[unions(finc)]
    out = np.zeros((35,len(P)), dtype=bool)
    for i,(t,z,w) in enumerate(parts):
        rows = [(127 ^ (1<<v)) & (~w if t>>v & 1 else 127) for v in A]
        cols = [sum(1<<v for v in A if rows[v]>>j & 1) for j in A]
        if np.any((pc[unions(cols) & (127 ^ q)]+cross)[1:] < 3):
            continue
        room = sum(np.minimum(d[j], pc[q & cols[j]]) for j in A)
        exp = pc[unions(rows) & (127 ^ q)]
        out[:,i] = (np.all(required <= room,axis=1) &
                    np.all((exp[None,:]+matched)[:,1:] >= 3,axis=1))
    return out

incA = [sum(1<<b for b,c in F if c == a) for a in A]
incB = [sum(1<<a for d,a in F if d == b) for b in A]
okA,okB = local(incA),local(incB)
I,J = np.where(pc[P[:,1]][:,None] + pc[P[:,1]][None,:] == 2)
good = okA.any(axis=0)[I] & okB.any(axis=0)[J]
I,J = I[good],J[good]
heavy = np.zeros(len(I),dtype=np.int16)
for e,(b,a) in enumerate(F):
    heavy |= (((P[I,2]>>a)&1) & ((P[J,2]>>b)&1)) << e
good = (heavy != 0) & ((heavy & (heavy-1)) == 0)
I,J = I[good],J[good]
E = np.array([int(h).bit_length()-1 for h in heavy[good]],dtype=np.int8)
U,W = P[I,0] | (P[J,2]<<7), P[I,2] | (P[J,0]<<7)

internal = [(u,v) for u in V for v in V if u != v and u//7 == v//7]
idx = {uv:i+1 for i,uv in enumerate(internal)}
def ban(t,w,off):
    return sum(1 << (idx[off+x,off+y]-1) for x in A if t>>x & 1
               for y in A if w>>y & 1)
left = [ban(t,w,0) for t,z,w in parts]
right = [ban(w,t,7) for t,z,w in parts]
bans = [left[i]|right[j] for i,j in zip(I,J)]

def orbit(m):
    for swap,fa,fb in it.product(range(2),repeat=3):
        a,b = list(A),list(A)
        if swap:
            a[:4]=b[:4]=[2,3,0,1]
        if fa:
            a[5],a[6]=6,5
        if fb:
            b[4],b[5]=5,4
        yield tuple(sorted((a[x],b[y]) for x,y in m))

# Independently count the upper bound for every labeled placement, without
# extrapolating counts from orbits. Use orbits only for the subsequent SAT run.
hist,seen,records = Counter(),set(),[]
for ai,am in enumerate(T):
    aa = [x for x in A if am>>x & 1]
    for bi,bm in enumerate(T):
        bb = [y for y in A if bm>>y & 1]
        js = np.flatnonzero(okA[ai,I] & okB[bi,J])
        for perm in it.permutations(bb):
            m = tuple(zip(aa,perm))
            sel = js
            for x,y in m:
                sel = sel[((U[sel] & (1<<x)) == 0) | ((W[sel] & (128<<y)) == 0)]
            es = set(E[sel].tolist())
            hist[len(es)] += 1
            if len(es) < 2 or m in seen:
                continue
            seen.update(orbit(m))
            dom = {}
            for e in es:
                ds = sorted({bans[j] for j in sel[E[sel] == e]},key=int.bit_count)
                minimal = []
                for d in ds:
                    if not any((c & d) == c for c in minimal):
                        minimal.append(d)
                dom[e] = minimal
            records.append((m,dom))
assert sum(hist.values()) == 7350
print("individual feasibility bound over all labeled placements:",sorted(hist.items()),flush=True)
records.sort(key=lambda t:(len(t[1]),sum(len(ds) for ds in t[1].values())),reverse=True)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def exact(lits,k):
    yield from ([-v for v in c] for c in it.combinations(lits,k+1))
    yield from (list(c) for c in it.combinations(lits,len(lits)-k+1))

Q = np.arange(1<<14,dtype=np.int16)
eligible = (pc >= 1) & (pc <= 11)
attempts,models,ncuts = Counter(),0,0
def search(m,dom,incumbent):
    global models,ncuts
    fixed = [(7+b,a) for b,a in F]+[(a,7+b) for a,b in m]
    base = [sum(1<<j for i,j in fixed if i == u) for u in V]
    clauses = []
    for u in V:
        needed_out = (3 if u < 7 else 4)-base[u].bit_count()
        needed_in = (4 if u < 7 else 3)-sum(i[1] == u for i in fixed)
        clauses.extend(exact([idx[i,j] for i,j in internal if i == u],needed_out))
        clauses.extend(exact([idx[i,j] for i,j in internal if j == u],needed_in))
    top = len(internal)
    gates = {}
    for e,ds in dom.items():
        top += 1
        gate = gates[e] = top
        selectors = []
        for d in ds:
            top += 1
            selectors.append(top)
            clauses.extend([[-top,-(i+1)] for i in bits(d)])
        clauses.append([-gate]+selectors)
    with Solver(name="g4",bootstrap_with=clauses) as s:
        for k in range(len(dom),incumbent,-1):
            for es in it.combinations(sorted(dom),k):
                attempts[k] += 1
                while s.solve(assumptions=[gates[e] for e in es]):
                    models += 1
                    model = set(s.get_model())
                    D = base.copy()
                    for i,(u,v) in enumerate(internal,1):
                        if i in model:
                            D[u] |= 1<<v
                    N = unions(D[:7])[Q & 127] | unions(D[7:])[Q >> 7]
                    bad = np.flatnonzero(eligible & (pc[N & (full ^ Q)] < 3))
                    if not len(bad):
                        return k,m,es,D
                    for x in bad[:32]:
                        u = int(x)
                        w = full ^ (u | int(N[x]))
                        assert w
                        s.add_clause([idx[i,j] for i,j in internal if u>>i & 1 and w>>j & 1])
                        ncuts += 1
    return None

best = None
bound = max(hist)
incumbent = 1  # already certified by direct deletions in the first run
seen_reps = 0
for m,dom in records:
    if len(dom) <= incumbent or time.monotonic()-start > 235:
        break
    r = search(m,dom,incumbent)
    seen_reps += 1
    if r is not None:
        best = r
        incumbent = r[0]
        print("attained:",incumbent,"after reps:",seen_reps,flush=True)
    if incumbent == bound:
        break
remaining = [len(d) for _,d in records[seen_reps:]]
print("global lower/upper:",incumbent,max([incumbent]+remaining),
      "SAT-tested orbits:",seen_reps,"subset queries:",sorted(attempts.items()),
      "models:",models,"lazy expansion clauses:",ncuts,flush=True)

if best:
    k,m,es,D = best
    def reach(rows,u,allowed):
        seen = 1<<u
        todo = seen
        while todo:
            b = todo & -todo
            todo ^= b
            new = rows[b.bit_length()-1] & allowed & ~seen
            todo |= new
            seen |= new
        return seen
    def trans(D):
        return [sum(1<<i for i in V if D[i]>>v & 1) for v in V]
    cuts = [sum(1<<x for x in z) for t in range(3) for z in it.combinations(V,t)]
    rev = trans(D)
    for s in cuts:
        allowed = full ^ s
        u = next(bits(allowed))
        assert reach(D,u,allowed) == reach(rev,u,allowed) == allowed
    cert = {}
    for u in V:
        for v in bits(D[u]):
            de = D.copy()
            de[u] ^= 1<<v
            for s in cuts:
                if s & ((1<<u)|(1<<v)):
                    continue
                shore = reach(de,u,full^s)
                if not (shore>>v & 1):
                    cert[u,v] = (s,shore)
                    break
    hc = {e:cert[7+b,a] for e,(b,a) in enumerate(F) if (7+b,a) in cert}
    assert len(hc) == k and len(cert) == 39+k
    assert [(D[v].bit_count(),rev[v].bit_count()) for v in V] == [(3,4)]*7+[(4,3)]*7
    print("matching, chosen heavy indices, paired adjacency masks:",m,es,D)
    print("strong after all",len(cuts),"deletions; critical arcs:",len(cert),"/49")
    print("critical heavy (tail,head) -> (separator mask, reachable shore mask):",
          {(7+F[e][0],F[e][1]):z for e,z in hc.items()})
```
