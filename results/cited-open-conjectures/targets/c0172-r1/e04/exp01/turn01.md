```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="centered_disks_"))
src = r'''
from collections import Counter
from itertools import combinations
from pysat.solvers import Minisat22
from time import monotonic

def bipyramid(k):
    return tuple(((i+1)%k, k, (i-1)%k, k+1) for i in range(k)) + (
        tuple(range(k)), tuple(reversed(range(k))))

def check_sphere(A):
    n = len(A)
    assert sum(map(len,A)) == 6*n-12 and min(map(len,A)) >= 4
    for v,row in enumerate(A):
        assert len(row) == len(set(row)) and v not in row
        for i,u in enumerate(row):
            w = row[(i+1)%len(row)]
            assert A[u][(A[u].index(w)+1)%len(A[u])] == v
            # Every triangle is facial: no separating triangle.
            assert set(row).intersection(A[u]) == {row[i-1],w}

def canon(A, root=None):
    n = len(A)
    deg = list(map(len,A))
    sig = [(deg[v],tuple(sorted(deg[u] for u in row))) for v,row in enumerate(A)]
    low = min(sig) if root is None else sig[root]
    best = None
    for v in (range(n) if root is None else (root,)):
        if sig[v] != low:
            continue
        row = A[v]
        m = min(sig[u] for u in row)
        for u in row:
            if sig[u] != m:
                continue
            for sign in (1,-1):
                ids = [-1]*n
                ids[v] = 0
                order, starts, out = [v], [u], bytearray()
                for j,a in enumerate(order):
                    r = A[a]
                    h = r.index(starts[j])
                    out.append(len(r))
                    for _ in r:
                        b = r[h]
                        if ids[b] < 0:
                            ids[b] = len(order)
                            order.append(b)
                            starts.append(a)
                        out.append(ids[b])
                        h = (h+sign)%len(r)
                if best is None or out < best:
                    best = out
    return bytes(best)

def children(A):
    x = len(A)
    for v,row in enumerate(A):
        d = len(row)
        for i in range(d):
            for j in range(i+2,d):
                if j-i == d-1:
                    continue
                a,b = row[i],row[j]
                other = row[j+1:] + row[:i]
                B = list(A)
                B[v] = row[i:j+1] + (x,)
                B.append((b,) + other + (a,v))
                for u,repl in ((a,(v,x)),(b,(x,v))):
                    z = A[u].index(v)
                    B[u] = A[u][:z] + repl + A[u][z+1:]
                for u in other:
                    z = A[u].index(v)
                    B[u] = A[u][:z] + (x,) + A[u][z+1:]
                yield tuple(B)

def next_level(level):
    got = {}
    for A in level:
        for B in children(A):
            k = canon(B)
            if k not in got:
                check_sphere(B)
                got[k] = B
    return list(got.values())

def disks(level, accept):
    for A in level:
        seen = set()
        for v,row in enumerate(A):
            drop = sum(len(A[u]) == 4 for u in row)
            if not accept(len(row),drop):
                continue
            k = canon(A,v)
            if k not in seen:
                seen.add(k)
                yield A,v,len(row),drop

def disk_data(A,root):
    V = [v for v in range(len(A)) if v != root]
    ix = {v:i for i,v in enumerate(V)}
    N = [tuple(ix[u] for u in A[v] if u != root) for v in V]
    F = sorted(tuple(sorted((ix[v],ix[u],ix[w])))
               for v in V for j,u in enumerate(A[v])
               for w in [A[v][j-1]]
               if u != root and w != root and v < min(u,w))
    assert len(set(F)) == len(F) == 2*len(A)-4-len(A[root])
    assert min(map(len,N)) >= 3
    return N,F

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def cover(A,root):
    N,F = disk_data(A,root)
    n,h = len(N),len(F)
    U,H = (1<<n)-1,(1<<h)-1
    corners = [sum(1<<v for v in f) for f in F]
    inc = [sum(1<<i for i,f in enumerate(F) if v in f) for v in range(n)]
    def X(v,c): return 1+4*v+c
    good = [4*n+1+v for v in range(n)]
    rainbow = [5*n+1+i for i in range(h)]
    clauses = []
    for v in range(n):
        clauses.append([X(v,c) for c in range(4)])
        for c,d in combinations(range(4),2):
            clauses.append([-X(v,c),-X(v,d)])
            # A neighborhood of size >=3 in colors intersects every color pair.
            clauses.append([-good[v]] + [X(u,e) for u in N[v] for e in (c,d)])
    for i,f in enumerate(F):
        for u,v in combinations(f,2):
            for c in range(4):
                clauses.append([-rainbow[i],-X(u,c),-X(v,c)])
    with Minisat22(bootstrap_with=clauses) as s, Minisat22() as missing:
        s.set_phases(good+rainbow)
        calls = 0
        def fit(r,g):
            nonlocal calls
            calls += 1
            if not s.solve(assumptions=[rainbow[i] for i in bits(r)] +
                                       [good[v] for v in bits(g)]):
                return None
            pos = {z for z in s.get_model() if z>0}
            col = tuple(next(c for c in range(4) if X(v,c) in pos) for v in range(n))
            R = sum(1<<i for i,f in enumerate(F) if len({col[v] for v in f})==3)
            G = sum(1<<v for v in range(n) if len({col[u] for u in N[v]})>=3)
            assert R&r == r and G&g == g
            return col,R,G

        M,count = 0,0
        while True:
            need = sum(1<<v for v in range(n) if not inc[v]&M)
            # If a rainbow face is centered, its missing fourth color gives
            # each corner a third neighbor color. Those corners need no
            # base-neighborhood constraint; all other base vertices do.
            w = fit(H,need)
            if w is None:
                w = fit(M,U)
                if w is None and need != U:
                    w = fit(M,need)
                if w is None:
                    print("UNSAT",dict(sphere=A,deleted=root,disk_rotation=N,
                                       faces=F,marked=[F[i] for i in bits(M)]),flush=True)
                    raise RuntimeError("Independent separator count needed")
                for i in list(bits(H ^ w[1])):
                    if not (w[1]>>i)&1:
                        t = fit(w[1] | (1<<i),w[2])
                        if t is not None: w = t
            for v in list(bits(U ^ w[2])):
                if not (w[2]>>v)&1:
                    t = fit(w[1],w[2] | (1<<v))
                    if t is not None: w = t
            col,R,G = w
            P = M
            bad = list(bits(U ^ G))
            for i in bits(M):
                q = P ^ (1<<i)
                if all(inc[v]&q for v in bad):
                    P = q
            assert P&M == P and M&R == M
            # Independently inspect actual open neighborhoods at the lower
            # endpoint, and the corner triples of every allowable extra face.
            seen = [{col[u] for u in row} for row in N]
            for i in bits(R):
                cc = {col[v] for v in F[i]}
                assert len(cc)==3
                if (P>>i)&1:
                    z, = set(range(4))-cc
                    for v in F[i]: seen[v].add(z)
            assert all(len(q)>=3 for q in seen)
            count += 1
            missing.add_clause([-(i+1) for i in bits(P)] +
                               [i+1 for i in bits(H ^ R)])
            if not missing.solve():
                return h,count,calls
            M = sum(1<<(z-1) for z in missing.get_model() if z>0)

def batch(levels, accept, deadline):
    stats = {}
    orders = Counter()
    for level in levels:
        for A,root,r,d in disks(level,accept):
            if monotonic()>deadline:
                return stats,orders,False
            h,k,c = cover(A,root)
            a = stats.setdefault((r,d),[0,0,0,0,0,0])
            a[0] += 1
            a[1] += 1<<h
            a[2] += k
            a[3] = max(a[3],k)
            a[4] += k==1
            a[5] += c
            orders[len(A)] += 1
    return stats,orders,True
'''
(work/"experiment.py").write_text(src)
exec(src)
import pickle
t = monotonic()
levels = [[bipyramid(4)]]
check_sphere(levels[0][0])
while len(levels[-1][0]) < 13:
    levels.append(next_level(levels[-1]))
with (work/"levels.pkl").open("wb") as f:
    pickle.dump(levels,f)
print("workspace",str(work),"sphere counts",list(map(len,levels)),
      "generation seconds",round(monotonic()-t,2),flush=True)
a,o,done = batch(levels,lambda r,d: r in (4,5) and d>=2,t+266)
print("short-hole batch complete",done,"disks by sphere order",sorted(o.items()))
print("rim,drop -> disks, certified masks, intervals, max intervals/disk, one-interval disks, coloring SAT calls")
for key,val in sorted(a.items()): print(key,val)
print("seconds",round(monotonic()-t,2))
```
