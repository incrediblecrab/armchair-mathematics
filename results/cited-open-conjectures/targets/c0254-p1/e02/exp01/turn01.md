```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from functools import cache
from math import comb

def encodings(deg):
    # Number vertices in discovery order, scanning each adjacency list once.
    n = len(deg)
    a = [0] * n
    def visit(i, t):
        if i == n:
            yield tuple(a)
            return
        if i == t:
            return
        k = deg[i] - a[i].bit_count()
        avail = [j for j in range(i+1, t) if a[j].bit_count() < deg[j]]
        for h in range(max(0, k-(n-t)), min(k, len(avail))+1):
            new = tuple(range(t, t+k-h))
            for old in combinations(avail, h):
                js = old + new
                mask = sum(1 << j for j in js)
                a[i] ^= mask
                for j in js:
                    a[j] ^= 1 << i
                yield from visit(i+1, t+len(new))
                for j in js:
                    a[j] ^= 1 << i
                a[i] ^= mask
    yield from visit(0, 1)

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def aliases(a):
    # All discovery-order encodings rooted at 0. The second port, if any,
    # is already distinguished from the remaining vertices by its degree.
    def walk(order, seen, i):
        if i == len(a):
            p = {v:j for j,v in enumerate(order)}
            yield tuple(sum(1 << p[w] for w in bits(a[v])) for v in order)
            return
        mask = a[order[i]] & ~seen
        new = tuple(bits(mask))
        assert len(new) <= 2
        yield from walk(order+new, seen|mask, i+1)
        if len(new) == 2:
            yield from walk(order+new[::-1], seen|mask, i+1)
    yield from walk((0,), 1, 0)

@cache
def masks(n):
    m = 1 << (n-1)
    allbits = (1 << m)-1
    black = [allbits]
    for v in range(1,n):
        s = 1 << (v-1)
        black.append((allbits // ((1 << (2*s))-1)) * (((1 << s)-1) << s))
    wt = {}
    for j in range(m):
        d = 2*(1+j.bit_count())-n
        wt[d] = wt.get(d,0) | (1 << j)
    good = {(u,v,w):(black[u]^black[v]) | (black[u]^black[w])
            for u,v,w in combinations(range(n),3)}
    return allbits, black, wt, good

def signature(a, p):
    n = len(a)
    legal, col, wt, good = masks(n)
    for v,adj in enumerate(a):
        for x,y in combinations(bits(adj),2):
            legal &= good[tuple(sorted((v,x,y)))]
    def free(v):
        x,y = bits(a[v])
        return (col[v]^col[x]) & (col[v]^col[y])
    def ds(mask):
        return frozenset(d for d,b in wt.items() if mask & b)
    fr = free(0)
    if p is None:
        return ds(legal), ds(legal & fr)
    fp = free(p)
    rows = []
    for r in (0,1):
        for c in (-1,1):
            for f in (0,1):
                m = legal & (fr if r else ~fr) & (col[p] if c==1 else ~col[p]) & (fp if f else ~fp)
                if m:
                    rows.append((r,c,f,tuple(sorted(ds(m)))))
    return tuple(rows)

def census(two):
    reps = {}
    for n in (range(4,13,2) if two else range(5,14,2)):
        seen, sigs = set(), set()
        count = 0
        for p in (range(1,n) if two else (None,)):
            deg = [2 if v in (0,p) else 3 for v in range(n)]
            for a in encodings(deg):
                if a in seen:
                    continue
                seen.update(aliases(a))
                assert a in seen
                count += 1
                sig = signature(a,p)
                sigs.add(sig)
                reps.setdefault(sig,a)
        print("blocks" if two else "lobes", n, "rooted isomorphism classes", count,
              "signatures at order", len(sigs), "cumulative", len(reps), flush=True)
    return reps

def join(a, port, b):
    n = len(a)
    out = list(a) + [adj << n for adj in b]
    out[port] |= 1 << n
    out[n] |= 1 << port
    return tuple(out)

def grow(sig, table):
    S,F = sig
    total, free = set(),set()
    for r,c,f,ds in table:
        # Crossing link: old root has sign -c. Same-color link: both ends free.
        old = {-c*x for x in S}
        if f:
            old.update(c*x for x in F)
        for d in ds:
            for x in old:
                total.add(d+x)
                if r:
                    free.add(d+x)
    return frozenset(total), frozenset(free)

def minimal(sigs):
    out = []
    for s,f in sorted(sigs,key=lambda z:len(z[0])+len(z[1])):
        if not any(a <= s and b <= f for a,b in out):
            out.append((s,f))
    return out

def show(sig):
    return tuple(tuple(sorted(x)) for x in sig)

def verify_candidate(a):
    from pysat.solvers import Solver
    from pysat.card import ITotalizer
    n = len(a)
    assert all(x.bit_count()==3 and not (x>>i & 1) for i,x in enumerate(a))
    assert all(a[j]>>i & 1 for i,x in enumerate(a) for j in bits(x))
    edges = [(i,j) for i,x in enumerate(a) for j in bits(x) if i<j]
    print("CANDIDATE vertices 0 through", n-1, "edges", edges, flush=True)
    cnf = []
    for i,x in enumerate(a,1):
        for j,k in combinations(bits(x),2):
            clause = [i,j+1,k+1]
            cnf.extend((clause,[-v for v in clause]))
    vs = list(range(1,n+1))
    with ITotalizer(lits=vs,ubound=n,top_id=n) as b, \
         ITotalizer(lits=[-v for v in vs],ubound=n,top_id=b.top_id) as w, \
         Solver(name="g4",bootstrap_with=cnf+b.cnf.clauses+w.cnf.clauses) as solver:
        out = set()
        for k in range(n+1):
            asm = ([-b.rhs[k]] if k<n else []) + ([-w.rhs[n-k]] if k else [])
            if solver.solve(assumptions=asm):
                out.add(2*k-n)
    print("Independent whole-graph SAT imbalance set:", sorted(out), flush=True)
    return out

@cache
def conv(a,b):
    if a.bit_count()>b.bit_count():
        a,b = b,a
    z = 0
    for j in bits(a):
        z |= b << j
    return z

def triples(reps,label):
    sigs = list(reps)
    off = max(abs(d) for s,f in sigs for d in s)
    enc = [(sum(1 << (off-d) for d in s), sum(1 << (off+d) for d in f)) for s,f in sigs]
    hist = Counter()
    target = sum(1 << (3*off-1+d) for d in (-2,0,2))
    for j,(sj,fj) in enumerate(enc):
        for i in range(j+1):
            si,fi = enc[i]
            ww = conv(si,sj)
            pair = ww | conv(fi,sj) | conv(si,fj)
            for k in range(j,len(enc)):
                sk,fk = enc[k]
                z = conv(pair,sk) | conv(ww,fk)
                hist[z & target] += 1
                if not z & target:
                    a = (0,)
                    for t in (i,j,k):
                        a = join(a,0,reps[sigs[t]])
                    full = {v-3*off+1 for v in bits(z)}
                    assert verify_candidate(a) == full | {-d for d in full}
                    raise SystemExit
    assert sum(hist.values()) == comb(len(sigs)+2,3)
    print(label, "triples", sum(hist.values()), "black-center target intersection histogram",
          {tuple(v-3*off+1 for v in bits(mask)):n for mask,n in hist.items()}, flush=True)

lobes = census(False)
blocks = census(True)
print("Base signature histogram by minimum realizing order:",dict(Counter(map(len,lobes.values()))))
print("Base minimal signatures:",list(map(show,minimal(lobes))))
triples(lobes,"base")
pool = dict(lobes)
front = dict(lobes)

def extend(front, pool):
    additions = {}
    for sig,a in front.items():
        for table,b in blocks.items():
            t = grow(sig,table)
            if t not in pool and t not in additions:
                p = next(i for i in range(1,len(b)) if b[i].bit_count()==2)
                additions[t] = join(b,p,a)
    pool.update(additions)
    return additions

for depth in (1,2):
    front = extend(front,pool)
    print("depth",depth,"new signatures",len(front),"total",len(pool),
          "max representative order",max(map(len,pool.values())),flush=True)
triples(pool,"through depth 2")

# A finite induction certificate may rule out arbitrarily many growth steps.
# Inclusion in BOTH full sets is preserved by every transfer and by the center join.
mins = minimal(lobes)
for step in range(1,9):
    extend({s:pool[s] for s in mins},pool)
    images = {grow(s,t) for s in mins for t in blocks}
    nxt = minimal(set(mins)|images)
    if set(nxt)==set(mins):
        print("Closed lower bounds:",list(map(show,mins)),
              "transfer inclusions verified:",len(mins)*len(blocks),flush=True)
        triples({s:pool[s] for s in mins},"arbitrary-depth minimal states")
        break
    mins = nxt
else:
    print("No induction closure in 8 steps.")
```
