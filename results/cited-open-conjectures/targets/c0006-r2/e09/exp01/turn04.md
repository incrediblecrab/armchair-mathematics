```python
from itertools import combinations
from functools import cache
from random import Random
from threading import Timer
from time import monotonic
from math import comb
from pysat.solvers import Solver

# Project out both rows. A suffix obstruction can now block all 22
# branches with one clause, rather than only the branch that found it.
n = 26
V = range(n)
pairs = list(combinations(V, 2))
E = {ab: k for k, ab in enumerate(pairs, 1)}
C = []
nv = len(E)
rng = Random(413)

def new():
    global nv
    nv += 1
    return nv

def neg(x):
    return not x if type(x) is bool else -x

def add(*xs):
    if not any(x is True for x in xs):
        C.append([x for x in xs if x is not False])

@cache
def path(m, a, b):
    if b-a+1 < m:
        return False
    if m == 1:
        return True
    if m % 2:
        old, inner = path(m,a,b-1), path(m-1,a+1,b)
    else:
        old, inner = path(m,a+1,b), path(m-1,a,b-1)
    x = -E[a,b]
    if old is False and inner is True:
        return x
    q = new()
    add(neg(old),q)
    add(-x,neg(inner),q)
    add(-q,old,x)
    add(-q,old,inner)
    if m >= 3:
        add(-q,path(m-2,a,b))
    return q

H = {(m,j):path(m,0,j) for m in (6,8) for j in range(m-1,n)}
for a,b in pairs:
    add(E[a,b],neg(path(8,a+1,b)))
# D(a,c): there exists a red a-b-c with a<b<c. Only the forward
# implication is needed: all obstruction clauses use D negatively.
D = {}
for a,c in pairs:
    if c-a < 2:
        continue
    d = D[a,c] = new()
    for b in range(a+1,c):
        add(-E[a,b],-E[b,c],d)
    for b in range(a):
        add(-d,-E[b,a],-E[b,c])
    for b in range(c+1,n):
        add(-d,-E[a,b],-E[c,b])
for a,b,c,d in combinations(V,4):
    add(-E[a,b],-E[b,c],-E[c,d],-E[a,d])

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

ALL = (1<<n)-1

def extension(features, want_rows=False):
    h6 = h8 = 0
    adj = [0]*n
    for m,a,b in features:
        if m==6:
            h6 |= 1<<a
        elif m==8:
            h8 |= 1<<a
        else:
            adj[a] |= 1<<b
            adj[b] |= 1<<a
    forbidden = 0
    for a in bits(h8):
        forbidden |= adj[a]
    if forbidden & h8:
        return None
    for p in (n,*bits(h6 & ~h8)):
        # p=n is the none branch. Before p only H6 needs red row 2;
        # after p every vertex needs at least one red row. H8 needs both.
        forced2 = h6 & ((1<<p)-1)
        tail = ALL & ~((1<<(p+1))-1)
        active = h8 | forced2 | tail
        if forbidden & active:
            continue
        remaining = active & ~h8
        red1 = red2 = h8
        ok = True
        while remaining:
            level = remaining & -remaining
            classes = [0,0]
            side = 0
            while level:
                classes[side] |= level
                remaining &= ~level
                nb = 0
                for a in bits(level):
                    nb |= adj[a]
                if nb & classes[side]:
                    ok = False
                    break
                level = nb & remaining
                side ^= 1
            if not ok or ((classes[0]&forced2) and (classes[1]&forced2)):
                ok = False
                break
            if classes[0]&forced2:
                classes.reverse()
            red1 |= classes[0]
            red2 |= classes[1]
        if ok:
            return (p,red1,red2) if want_rows else True
    return None

def analyze(red):
    @cache
    def witness(m,a,b):
        if b-a+1<m:
            return ()
        if m==1:
            return (a,)
        if m%2:
            old = witness(m,a,b-1)
            if old:
                return old
            if E[a,b] not in red:
                inner = witness(m-1,a+1,b)
                if inner:
                    return (a,)+inner
        else:
            old = witness(m,a+1,b)
            if old:
                return old
            if E[a,b] not in red:
                inner = witness(m-1,a,b-1)
                if inner:
                    return (b,)+inner
        return ()
    evidence = {}
    for (m,j),lit in H.items():
        w = witness(m,0,j)
        if w:
            evidence[m,j,-1] = tuple(-E[min(x,y),max(x,y)] for x,y in zip(w,w[1:]))
    for a,c in D:
        for b in range(a+1,c):
            if E[a,b] in red and E[b,c] in red:
                evidence[0,a,c] = (E[a,b],E[b,c])
                break
    return evidence

def feature_lit(f):
    m,a,b = f
    return H[m,a] if m else D[a,b]

def shrink(fs):
    # All features are positive obstructions. Deleting true features
    # relaxes the original two-row problem, even if the least p changes.
    fs = list(fs)
    rng.shuffle(fs)
    step = max(1,len(fs)//2)
    while True:
        i = 0
        while i<len(fs):
            trial = fs[:i]+fs[i+step:]
            if extension(trial) is None:
                fs = trial
            else:
                i += step
        if step==1:
            return fs
        step = (step+1)//2

def verify(red,row):
    p,r1,r2 = row
    A = [[False]*28 for _ in range(28)]
    for (a,b),i in E.items():
        A[a+2][b+2] = A[b+2][a+2] = i in red
    for u,r in enumerate((r1,r2)):
        for j in bits(r):
            A[u][j+2] = A[j+2][u] = True
    print("HEX"," ".join(format(sum(int(A[a][b])<<(b-a-1)
          for b in range(a+1,28)),"x") for a in range(28)),flush=True)
    mc = sum(A[a][b] and A[b][c] and A[c][d] and A[d][a]
             for a,b,c,d in combinations(range(28),4))
    ap = [0]*3
    for a,b,c,d,e,f,g,h,i in combinations(range(28),9):
        if not (A[a][i] or A[i][b] or A[b][h] or A[h][c] or
                A[c][g] or A[g][d] or A[d][f] or A[f][e]):
            ap[int(a<2)+int(b<2)] += 1
    print("p",None if p==n else p+3,"MC4",mc,"of",comb(28,4),
          "AP9",ap,"of",comb(28,9),flush=True)
    assert mc==0 and sum(ap)==0

parent = [int(x,16) for x in
          "2dffc0 3ffe00 1fff00 5bff8 3ffc0 16ffe b7ff ff80 7fd0 3fe0 ff0 fc0 7e0 290 1c8 a4 52 29 0 0 0 0 0 0".split()]
labels = [a for a in range(24) for _ in range(1+(a in (0,7,8,13)))][2:]
seed = {i for (a,b),i in E.items() if labels[a]!=labels[b]
        and (parent[labels[a]]>>(labels[b]-labels[a]-1))&1}
initial = monotonic()
seen = cuts = flips = 0
best = 1000
blocked = set()
print("suffix edges",len(E),"variables",nv,"base clauses",len(C),flush=True)
with Solver(name="mcb",bootstrap_with=C) as s:
    s.set_phases([i if i in seed else -i for i in E.values()])
    while (left:=245-(monotonic()-initial))>1:
        tm = Timer(min(16,left),s.interrupt)
        tm.start()
        try:
            ans = s.solve_limited(expect_interrupt=True)
        finally:
            tm.cancel()
            tm.join()
            s.clear_interrupt()
        if ans is False:
            print("PROJECTED UNSAT; independent refutation still required",flush=True)
            break
        if ans is None:
            print("UNKNOWN so far; suffixes",seen,"cuts",cuts,
                  "conflicts",s.accum_stats()["conflicts"],flush=True)
            continue
        model = set(s.get_model())
        red = model.intersection(E.values())
        evidence = analyze(red)
        assert all((H[m,j] in model)==((m,j,-1) in evidence) for m,j in H)
        assert all(feature_lit(f) in model for f in evidence)
        seen += 1
        row = extension(evidence,True)
        if row is not None:
            verify(red,row)
            break
        for rep in range(5):
            core = shrink(evidence)
            key = tuple(sorted(feature_lit(f) for f in core))
            if key in blocked:
                continue
            assert extension(core) is None
            assert all(extension(core[:k]+core[k+1:]) for k in range(len(core)))
            blocked.add(key)
            s.add_clause([-x for x in key])
            fixed = set(z for f in core for z in evidence[f])
            assert all(z in model for z in fixed)
            # Also block the explicit edge witnesses, for propagation.
            s.add_clause([-x for x in sorted(fixed)])
            cuts += 1
            if len(fixed)<best:
                best = len(fixed)
                print("all-p obstruction on an avoiding suffix; fixed edges",best,
                      "free suffix edges",325-best,"core",
                      [(m,a+3,b+3 if m==0 else None) for m,a,b in core],
                      "signed edges (+red,-blue)",
                      [("R" if z>0 else "B",*(v+3 for v in pairs[abs(z)-1]))
                       for z in sorted(fixed,key=abs)],flush=True)
        if seen<=3 or seen%100==0:
            print("suffixes",seen,"cuts",cuts,"last H6/H8",
                  [sum(f[0]==m for f in evidence) for m in (6,8)],flush=True)
    print("tested avoiding suffixes",seen,"distinct all-branch cuts",cuts,
          "smallest witnessed edge core",best if cuts else None,
          "seconds",round(monotonic()-initial,2),flush=True)
```
