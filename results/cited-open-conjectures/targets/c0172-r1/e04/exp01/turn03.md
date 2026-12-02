```python
from collections import Counter
from itertools import combinations
from time import monotonic
from pysat.solvers import Minisat22

start = monotonic()
deadline = start + 268

def bipyramid(k):
    return tuple(((v+1)%k,k,(v-1)%k,k+1) for v in range(k)) + (
        tuple(range(k)),tuple(reversed(range(k))))

def check(A):
    assert sum(map(len,A)) == 6*len(A)-12 and min(map(len,A)) >= 4
    for v,row in enumerate(A):
        assert len(row) == len(set(row)) and v not in row
        for j,u in enumerate(row):
            w = row[(j+1)%len(row)]
            assert A[u][(A[u].index(w)+1)%len(A[u])] == v
            assert set(row).intersection(A[u]) == {row[j-1],w}

def signatures(A):
    return [(len(r),tuple(sorted(len(A[u]) for u in r))) for r in A]

def canon(A,S,root=None):
    best = None
    low = min(S) if root is None else S[root]
    for v in (range(len(A)) if root is None else (root,)):
        if S[v] != low: continue
        m = min(S[u] for u in A[v])
        for u in A[v]:
            if S[u] != m: continue
            for sign in (1,-1):
                ids = [-1]*len(A)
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

def next_level(level):
    got = {}
    for A in level:
        for B in children(A):
            k = canon(B,signatures(B))
            if k not in got:
                check(B)
                got[k] = B
    return list(got.values())

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def cover(A,root):
    V = [v for v in range(len(A)) if v != root]
    ix = {v:i for i,v in enumerate(V)}
    N = [tuple(ix[u] for u in A[v] if u != root) for v in V]
    F = sorted(tuple(sorted((ix[v],ix[u],ix[w]))) for v in V
               for j,u in enumerate(A[v]) for w in [A[v][j-1]]
               if u != root and w != root and v < min(u,w))
    n,h = len(N),len(F)
    assert min(map(len,N)) >= 3 and len(set(F)) == h == 2*len(A)-4-len(A[root])
    U,H = (1<<n)-1,(1<<h)-1
    inc = [0]*n
    for i,f in enumerate(F):
        for v in f: inc[v] |= 1<<i
    X = [tuple(range(4*v+1,4*v+5)) for v in range(n)]
    good = [4*n+1+v for v in range(n)]
    rainbow = [5*n+1+i for i in range(h)]
    clauses = list(X)
    for v in range(n):
        for c,d in combinations(range(4),2):
            clauses.append((-X[v][c],-X[v][d]))
            clauses.append([-good[v]] + [X[u][e] for u in N[v] for e in (c,d)])
    for i,f in enumerate(F):
        for u,v in combinations(f,2):
            for c in range(4):
                clauses.append((-rainbow[i],-X[u][c],-X[v][c]))
    with Minisat22(bootstrap_with=clauses) as s, Minisat22() as missing:
        s.set_phases(good+rainbow)
        def fit(r,g):
            if not s.solve(assumptions=[rainbow[i] for i in bits(r)] +
                                       [good[v] for v in bits(g)]): return None
            model = s.get_model()
            col = tuple(next(c for c,z in enumerate(xs) if model[z-1]>0) for xs in X)
            R = sum(1<<i for i,(a,b,c) in enumerate(F) if len({col[a],col[b],col[c]})==3)
            G = sum(1<<v for v,row in enumerate(N) if len({col[u] for u in row})>=3)
            assert R&r == r and G&g == g
            return col,R,G

        M,count = 0,0
        while True:
            need = sum(1<<v for v in range(n) if not inc[v]&M)
            w = fit(H,need)
            if w is None:
                w = fit(M,U)
                if w is None and need != U: w = fit(M,need)
                if w is None:
                    print("CANDIDATE",dict(sphere=A,deleted=root,disk_rotation=N,
                                           faces=F,marked=[F[i] for i in bits(M)]),flush=True)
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
            assert P&M == P and M&R == M
            seen = [{col[u] for u in row} for row in N]
            for i in bits(R):
                cc = {col[v] for v in F[i]}
                assert len(cc)==3
                if P & (1<<i):
                    z, = set(range(4))-cc
                    for v in F[i]: seen[v].add(z)
            assert all(len(q)>=3 for q in seen)
            count += 1
            if P==0 and R==H:
                assert count==1
                return h,count
            missing.add_clause([-(i+1) for i in bits(P)] + [i+1 for i in bits(H ^ R)])
            if not missing.solve(): return h,count
            M = sum(1<<(z-1) for z in missing.get_model() if z>0)

by_order,by_rim,by_drop = {},{},{}
def record(tab,key,h,k):
    a = tab.setdefault(key,[0,0,0,0,0])
    a[0] += 1
    a[1] += 1<<h
    a[2] += k
    a[3] += k==1
    a[4] = max(a[4],k)

level = [bipyramid(4)]
check(level[0])
hard = (0,None)
for n in range(6,16):
    if n>6: level = next_level(level)
    print("order",n,"generated spheres",len(level),"elapsed",round(monotonic()-start,1),flush=True)
    completed = 0
    for j,A in enumerate(level):
        if monotonic() >= deadline: break
        S = signatures(A)
        multiplicities = Counter(S)
        seen = set()
        for v,row in enumerate(A):
            if multiplicities[S[v]]>1:
                code = canon(A,S,v)
                if code in seen: continue
                seen.add(code)
            r,d = len(row),sum(len(A[u])==4 for u in row)
            h,k = cover(A,v)
            record(by_order,n,h,k)
            record(by_rim,r,h,k)
            record(by_drop,d,h,k)
            if k>hard[0]: hard = (k,(n,j,v,r,d,A))
        completed += 1
    print("finished spheres",completed,"of",len(level),
          "order stats",by_order.get(n),"elapsed",round(monotonic()-start,1),flush=True)
    if completed != len(level) or monotonic() >= deadline: break
print("columns: disks, certified face masks, verified intervals, one-interval disks, maximum intervals")
print("orders",sorted(by_order.items()))
print("rims",sorted(by_rim.items()))
print("number of degree-three rim vertices",sorted(by_drop.items()))
print("hardest: intervals; sphere order,index,deleted vertex,rim,drop,sphere rotation",hard)
```
