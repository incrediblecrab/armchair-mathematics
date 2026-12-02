```python
from collections import Counter
from itertools import combinations
from time import monotonic
from pysat.solvers import Minisat22

start = monotonic()
deadline = start + 276
pairs = tuple(combinations(range(4), 2))

def octa():
    return tuple(((v+1)%4,4,(v-1)%4,5) for v in range(4)) + ((0,1,2,3),(3,2,1,0))

def check(A):
    assert min(map(len,A)) >= 4 and sum(map(len,A)) == 6*len(A)-12
    for v,row in enumerate(A):
        assert len(row) == len(set(row)) and v not in row
        for j,u in enumerate(row):
            w = row[(j+1)%len(row)]
            assert A[u][(A[u].index(w)+1)%len(A[u])] == v
            assert set(row).intersection(A[u]) == {row[j-1],w}

def signatures(A):
    ds = list(map(len,A))
    return [(len(r),tuple(sorted(ds[u] for u in r))) for r in A]

def canon(A,S,root=None):
    n = len(A)
    best = None
    low = min(S) if root is None else S[root]
    for v in (range(n) if root is None else (root,)):
        if S[v] != low: continue
        m = min(S[u] for u in A[v])
        for u in A[v]:
            if S[u] != m: continue
            for sign in (1,-1):
                ids = [-1]*n
                ids[v] = 0
                order,starts,out = [v],[u],bytearray()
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
                if best is None or out < best: best = out
    return bytes(best)

def children(A):
    x = len(A)
    for v,row in enumerate(A):
        d = len(row)
        for i in range(d):
            for j in range(i+2,d):
                if j-i == d-1: continue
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

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def record(table,key,h,k):
    a = table.setdefault(key,[0,0,0,0,0])
    a[0] += 1
    a[1] += 1<<h
    a[2] += k
    a[3] += k==1
    a[4] = max(a[4],k)

def scan_sphere(A,S,by_rim,by_drop):
    n = len(A)
    F = [(v,u,r[j-1]) for v,r in enumerate(A) for j,u in enumerate(r)
         if v < min(u,r[j-1])]
    nf = len(F)
    assert nf == 2*n-4
    inc = [0]*n
    for i,f in enumerate(F):
        for v in f: inc[v] |= 1<<i
    X = [tuple(range(5*v+1,5*v+6)) for v in range(n)]
    good = list(range(5*n+1,6*n+1))
    rainbow = list(range(6*n+1,6*n+nf+1))
    all_good,all_proper = 6*n+nf+1,6*n+nf+2
    ne = all_proper
    edge = {}
    clauses = list(X)
    for v,row in enumerate(A):
        clauses.extend((-a,-b) for a,b in combinations(X[v],2))
        clauses.append((-all_good, X[v][4],good[v]))
        for c,d in pairs:
            clauses.append([-good[v]] + [X[u][e] for u in row for e in (c,d)])
        for u in row:
            if u>v:
                ne += 1
                edge[v,u] = ne
                clauses.append((-all_proper,ne))
                for c in range(4):
                    clauses.append((-ne,-X[v][c],-X[u][c]))
    for i,f in enumerate(F):
        for u,v in combinations(f,2):
            clauses.append((-rainbow[i],edge[min(u,v),max(u,v)]))
    # Color 4 denotes exactly the deleted vertex, never a neighbor color.
    # Symmetry breaking uses only permutations of the four actual colors.
    clauses.extend([(-X[0][j],) for j in (1,2,3)])
    clauses.extend([(-X[1][j],) for j in (2,3)])
    clauses.append((-X[2][3],))
    multiplicities,roots = Counter(S),set()
    with Minisat22(bootstrap_with=clauses) as s:
        for root,row in enumerate(A):
            if multiplicities[S[root]]>1:
                code = canon(A,S,root)
                if code in roots: continue
                roots.add(code)
            fix = [xs[4] if v==root else -xs[4] for v,xs in enumerate(X)]
            H = ((1<<nf)-1) ^ inc[root]
            U = ((1<<n)-1) ^ (1<<root)
            V = list(bits(U))
            N = {v:tuple(u for u in A[v] if u!=root) for v in V}
            assert all(len(q)>=3 for q in N.values())
            faces = list(bits(H))

            def fit(r,g):
                req = fix + ([all_proper] if r==H else [rainbow[i] for i in bits(r)])
                req += [all_good] if g==U else [good[v] for v in bits(g)]
                if not s.solve(assumptions=req): return None
                model = s.get_model()
                col = [next(c for c,z in enumerate(xs) if model[z-1]>0) for xs in X]
                assert col[root]==4 and all(col[v]<4 for v in V)
                G = sum(1<<v for v in V if len({col[u] for u in N[v]})>=3)
                R = sum(1<<i for i in faces if len({col[u] for u in F[i]})==3)
                assert R&r==r and G&g==g
                return col,R,G

            def cover():
                w = fit(H,U)
                if w is not None: return 1
                M = k = 0
                with Minisat22() as missing:
                    while True:
                        need = sum(1<<v for v in V if not inc[v]&M)
                        w = fit(H,need) if M else None
                        if w is None:
                            w = fit(M,U)
                            if w is None and need!=U: w = fit(M,need)
                            if w is None:
                                print("CANDIDATE",dict(sphere=A,deleted=root,
                                      disk_rotation=N, marked=[F[i] for i in bits(M)]),flush=True)
                                raise SystemExit
                            for i in list(bits(H ^ w[1])):
                                if not w[1] & (1<<i):
                                    t = fit(w[1] | (1<<i),w[2])
                                    if t is not None: w = t
                        for v in list(bits(U ^ w[2])):
                            if not w[2] & (1<<v):
                                t = fit(w[1],w[2] | (1<<v))
                                if t is not None: w = t
                        col,R,G = w
                        P = M
                        bad = list(bits(U ^ G))
                        for i in bits(M):
                            q = P ^ (1<<i)
                            if all(inc[v]&q for v in bad): P = q
                        seen = {v:{col[u] for u in N[v]} for v in V}
                        for i in bits(P):
                            z, = set(range(4)) - {col[u] for u in F[i]}
                            for u in F[i]: seen[u].add(z)
                        assert all(len(q)>=3 for q in seen.values()) and P&M==P and M&R==M
                        k += 1
                        missing.add_clause([-(i+1) for i in bits(P)] +
                                           [i+1 for i in bits(H ^ R)])
                        if not missing.solve(): return k
                        M = H & sum(1<<(z-1) for z in missing.get_model() if z>0)
            k = cover()
            record(by_rim,len(row),len(faces),k)
            record(by_drop,sum(len(A[u])==4 for u in row),len(faces),k)

level = [octa()]
for n in range(7,16):
    unique = {}
    for A in level:
        for B in children(A):
            key = canon(B,signatures(B))
            if key not in unique:
                check(B)
                unique[key] = B
    level = list(unique.values())
assert len(level)==6244
by_rim,by_drop,found = {},{},set()
parents = 0
for j,A in enumerate(level):
    if monotonic()>deadline: break
    for B in children(A):
        S = signatures(B)
        code = canon(B,S)
        if code not in found:
            check(B)
            scan_sphere(B,S,by_rim,by_drop)
            found.add(code)
    parents = j+1
    if parents%1000==0:
        print("parents",parents,"new order-16 spheres",len(found),
              "elapsed",round(monotonic()-start,1),flush=True)
print("order 16: processed parents",parents,"of",len(level),"distinct spheres",len(found))
print("disks, mask instances, verified intervals, one-interval disks, maximum intervals")
print("by rim",sorted(by_rim.items()))
print("by drop",sorted(by_drop.items()))
print("totals",[sum(a[i] for a in by_rim.values()) for i in range(4)] +
      [max(a[4] for a in by_rim.values())],"seconds",round(monotonic()-start,1))
```
