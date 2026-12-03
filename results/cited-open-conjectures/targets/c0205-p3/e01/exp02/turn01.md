```python
from itertools import product, combinations
from collections import Counter
import networkx as nx
import time

# Explicit pairing convention: start with two banks of circulants. In each
# fiber swap the heads of X_i -> X_(i+1) and Y_i -> Y_(i+1) for even i,
# then add X_i -> Y_i at every position. No other arcs change.
def graph(m, sx, sy, rx, ry):
    L = 2*m
    def v(b, f, i):
        return (2*b + f)*L + i % L
    A = [0]*(4*L)
    for b, f, i in product(range(2), range(2), range(L)):
        u = v(b, f, i)
        dest = [v(b if i % 2 else 1-b, f, i+1),
                v(b, f, i+(sx, sy)[b]),
                v(b, 1-f, i+(rx, ry)[b])]
        if b == 0:
            dest.append(v(1, f, i))
        assert u not in dest and len(set(dest)) == len(dest)
        A[u] = sum(1 << w for w in dest)
    heavy = [(v(0,0,0),v(1,0,1)), (v(0,0,0),v(1,0,0)),
             (v(0,0,1),v(1,0,1))]
    roots = [v(b,0,i) for b,i in product(range(2),range(2))]
    return A, heavy, roots

def bits(mask):
    while mask:
        h = mask & -mask
        yield h.bit_length()-1
        mask ^= h

def split(A):
    n = len(A)
    return [1 << (n+i) for i in range(n)] + list(A)

# Unit capacities on split vertices AND on original arcs: a direct arc
# contributes at most one. After deleting a heavy arc the upper bound is 3.
def packing(base, u, v, deleted=False, limit=3):
    R = base.copy()
    src = u + len(R)//2
    if deleted:
        assert R[src] & (1 << v)
        R[src] ^= 1 << v
    for value in range(limit):
        seen = 1 << src
        pred = {}
        queue = [src]
        for x in queue:
            new = R[x] & ~seen
            if new & (1 << v):
                pred[v] = x
                break
            seen |= new
            for y in bits(new):
                pred[y] = x
                queue.append(y)
        else:
            return value
        y = v
        while y != src:
            x = pred[y]
            R[x] ^= 1 << y
            R[y] |= 1 << x
            y = x
    return limit

def reach(A, u, S):
    seen = 1 << u
    todo = seen
    while todo:
        h = todo & -todo
        todo ^= h
        new = A[h.bit_length()-1] & ~(seen | S)
        seen |= new
        todo |= new
    return seen

def certify(A, heavy):
    n = len(A)
    full = (1 << n)-1
    rev = [0]*n
    for u,row in enumerate(A):
        for v in bits(row):
            rev[v] |= 1 << u
    checked = 0
    for j in range(3):
        for ss in combinations(range(n), j):
            S = sum(1 << w for w in ss)
            rem = full ^ S
            root = (rem & -rem).bit_length()-1
            assert reach(A,root,S) == rem == reach(rev,root,S)
            checked += 1
    cuts = []
    for u,v in heavy:
        B = A.copy()
        B[u] ^= 1 << v
        for a,b in combinations((w for w in range(n) if w not in (u,v)),2):
            F = reach(B,u,(1 << a)|(1 << b))
            if not (F >> v) & 1:
                cuts.append((u,v,(a,b),list(bits(F))))
                break
        else:
            raise AssertionError("no separator")
    print("verified intact deletion sets:", checked, "heavy cuts (u,v,S,reachable):", cuts)
    print("degree histogram (in,out):", dict(Counter(
        (rev[i].bit_count(),A[i].bit_count()) for i in range(n))))
    print("adjacency by vertex ID:", [list(bits(row)) for row in A])

def run():
    start = time.monotonic()
    for m in range(2, 9):
        L = 2*m
        hist = [Counter() for _ in range(3)]
        tested = intact_fail = 0
        for P in product(range(2,L),range(2,L),range(L),range(L)):
            A, heavy, roots = graph(m,*P)
            B = split(A)
            tested += 1
            for j,(u,v) in enumerate(heavy):
                c = packing(B,u,v,True)
                hist[j][c] += 1
                if c == 3:
                    if m == 2 and hist[j][3] == 1:
                        H = nx.DiGraph()
                        H.add_edges_from((x,y) for x,row in enumerate(A) for y in bits(row))
                        H.remove_edge(u,v)
                        paths = list(nx.node_disjoint_paths(H,u,v))
                        assert len(paths) == 3
                        print("sample rejection (m,shifts,deleted,paths):",m,P,(u,v),paths)
                    break
            else:
                if all(packing(B,u,v) == 3 for u in roots
                       for v in range(len(A)) if u != v):
                    print("CANDIDATE m, (sx,sy,rx,ry):",m,P)
                    certify(A,heavy)
                    return
                intact_fail += 1
            if tested % 256 == 0 and time.monotonic()-start > 235:
                print("partial m",m,"tuples",tested,"cut histograms",
                      [dict(h) for h in hist],"failed intact",intact_fail)
                return
        print("complete m",m,"tuples",tested,"sequential cut histograms",
              [dict(h) for h in hist],"failed intact",intact_fail,flush=True)

run()
```
