```python
from itertools import combinations
from collections import Counter
from math import comb, factorial
import numpy as np

A = [57344,10304,20520,36880,45064,18692,9218,35584,
     1664,1472,833,4258,28,67,39,25]
V = (1 << 16) - 1

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def transpose(a):
    return [sum(1 << u for u in range(16) if a[u] >> v & 1)
            for v in range(16)]

P = {u for u in range(16) if A[u].bit_count() > 3}
Q = {v for v,a in enumerate(transpose(A)) if a.bit_count() > 3}
assert not P & Q and len(P) == len(Q) == 8
H = [(u,v) for u in sorted(P) for v in bits(A[u]) if v in Q]
T = [(u,v) for u in sorted(Q) for v in bits(A[u]) if v in P]
core = [i for i,(u,v) in enumerate(H) if A[v] >> u & 1]
assert (len(H),len(T),len(core)) == (18,10,10)
fixed = A.copy()
for u,v in H + T:
    fixed[u] ^= 1 << v

# Every zero-crossing cut and every sole-heavy-crossing cut must have
# no fixed internal arc crossing it. Enumerate exactly those partitions.
left, right = [], []
nb = [0] * (1 << 16)
for L in range(1,V):
    b = L & -L
    nb[L] = nb[L ^ b] | fixed[b.bit_length()-1]
    boundary = nb[L] & (V ^ L)
    room = 2 - boundary.bit_count()
    if room < 0:
        continue
    rest = V ^ (L | boundary)
    for s in range(room+1):
        for extra in combinations(bits(rest),s):
            R = rest ^ sum(1 << u for u in extra)
            if R:
                left.append(L)
                right.append(R)

ll = np.array(left,dtype=np.uint32)
rr = np.array(right,dtype=np.uint32)
M = (1 << len(left)) - 1
def crossing(u,v):
    a = ((ll >> u) & (rr >> v) & 1).astype(np.uint8)
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

C = [[crossing(u,v) for v in range(16)] for u in range(16)]
hc = [C[u][v] for u,v in H]
tc = [C[u][v] for u,v in T]
# For each deleted reverse support, cuts with no retained reverse arc crossing.
revok = []
for m in range(1 << len(T)):
    z = M
    for j,f in enumerate(tc):
        if not (m >> j & 1):
            z &= ~f
    revok.append(z)

choices = []
for u,v in H:
    row = []
    for j,(q,p) in enumerate(T):
        if u == p or q == v or A[u] >> p & 1 or A[q] >> v & 1:
            continue
        additions = (1 << (16*u+p)) | (1 << (16*q+v))
        row.append((1 << j,additions,M ^ (C[u][p] | C[q][v]),j))
    choices.append(row)

def forest(keep):
    parent = list(range(16))
    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i
    for i in keep:
        u,v = H[i]
        x,y = root(u),root(v)
        if x == y:
            return False
        parent[x] = y
    return True

def reconstruct(pairs):
    a = A.copy()
    for i,j in pairs:
        u,v = H[i]
        q,p = T[j]
        assert a[u] >> v & 1 and a[q] >> p & 1
        assert not (a[u] >> p & 1 or a[q] >> v & 1)
        a[u] ^= (1 << v) | (1 << p)
        a[q] ^= (1 << p) | (1 << v)
    return a

deletions = [sum(1 << u for u in S) for k in range(3)
             for S in combinations(range(16),k)]
assert len(deletions) == 137

def reach(a,start,live):
    seen = todo = 1 << start
    while todo:
        b = todo & -todo
        todo ^= b
        add = a[b.bit_length()-1] & live & ~seen
        todo |= add
        seen |= add
    return seen

def independent_check(a):
    back = transpose(a)
    for S in deletions:
        live = V ^ S
        start = (live & -live).bit_length()-1
        assert reach(a,start,live) == reach(back,start,live) == live
    witnesses, dispensable = [], []
    for u in range(16):
        for v in bits(a[u]):
            a[u] ^= 1 << v
            w = None
            for S in deletions:
                if S & ((1 << u) | (1 << v)):
                    continue  # D-e-S equals D-S in this case
                L = reach(a,u,V ^ S)
                if not L >> v & 1:
                    if w is None:
                        w = (u,v,L,S,V ^ (S | L))
            a[u] ^= 1 << v
            if w is None:
                dispensable.append((u,v))
            else:
                x,y,L,S,R = w
                assert [(i,j) for i in bits(L) for j in bits(a[i] & R)] == [(x,y)]
                witnesses.append(w)
    return witnesses,dispensable

print("P,Q,core-heavy-indices:",sorted(P),sorted(Q),core,
      "fixed-compatible cuts:",len(left),flush=True)

def search(k):
    hist = Counter()
    failed = supports = simple = 0
    best, bestpairs = -1, None
    for deleted in combinations(core,k):
        keep = [i for i in range(len(H)) if i not in deleted]
        if not forest(keep):
            continue
        supports += 1
        zero, once = M, 0
        for i in keep:
            f = hc[i]
            once = (once & ~f) | (zero & f)
            zero &= ~f
        witness = [once & hc[i] for i in keep]
        order = sorted(deleted,key=lambda i:len(choices[i]))
        path = []
        def dfs(d,used,added,allowed):
            nonlocal failed,simple,best,bestpairs
            if d == k:
                simple += 1
                valid = allowed & revok[used]
                if valid & zero:
                    failed += 1
                    return
                score = sum(bool(valid & w) for w in witness)
                hist[score] += 1
                if score > best:
                    best, bestpairs = score, tuple(path)
                return
            i = order[d]
            for jb,new,ok,j in choices[i]:
                if (used & jb) or (added & new):
                    continue
                path.append((i,j))
                dfs(d+1,used | jb,added | new,allowed & ok)
                path.pop()
        dfs(0,0,0,M)
    print("switches",k,"raw",comb(10,k)**2*factorial(k),
          "forest heavy supports",supports,"legal forest pairings",simple,
          "not strong-3",failed,"strong-3 histogram by critical heavy count",
          sorted(hist.items()),flush=True)
    if bestpairs is not None:
        a = reconstruct(bestpairs)
        ws,ds = independent_check(a)
        assert len(ds) == 18-k-best and len(ws)+len(ds) == 56
        deg = Counter((x.bit_count(),y.bit_count()) for x,y in zip(a,transpose(a)))
        print("best masks",a,"(out,in)",dict(deg),"passed 137/137",
              "critical",len(ws),"/56","dispensable",ds,flush=True)
        if not ds:
            print("COUNTEREXAMPLE k=3; (tail,head,L,S,R) masks",ws,flush=True)

search(5)
search(6)
```
