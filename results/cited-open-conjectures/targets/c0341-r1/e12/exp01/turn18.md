```python
from collections import Counter, deque
from itertools import combinations
from hashlib import sha256
from pysat.solvers import Solver

# Independently enumerate the square disks needed by the host exclusion,
# without the suppressed-core catalog or any assumption on dual embeddings.
# A square containing four 9-faces has 17 vertices and 20 edges. Starting
# with its boundary, exactly three open ears must be added. In a 2-connected
# plane disk an unfinished face always admits such an ear: a missing chord,
# or a path through an interior component between two distinct attachments.
square = (0, 1, 2, 3)
initial = frozenset((min(x,y), max(x,y)) for x,y in zip(square, square[1:]+square[:1]))
def bound(h, r):
    # r final faces inside this current simple cycle of length h.
    if r == 1:
        return h == 9
    return h >= 3 and (9*r-h) % 2 == 0 and (9*r-h)//2 >= r-1

def disks(parts, edges, n):
    k = next((i for i,(_,r) in enumerate(parts) if r > 1), None)
    if k is None:
        assert n == 17 and len(edges) == 20
        yield [f for f,r in parts], edges
        return
    f, r = parts[k]
    for i,j in combinations(range(len(f)), 2):
        u,w = f[i],f[j]
        left, right = f[i:j+1], f[j:]+f[:i+1]
        for a in range(1, r):
            for length in range(1, 19-n):
                if not (bound(len(left)-1+length, a) and
                        bound(len(right)-1+length, r-a)):
                    continue
                path = (u,)+tuple(range(n,n+length-1))+(w,)
                new = {(min(x,y),max(x,y)) for x,y in zip(path,path[1:])}
                if new & edges:
                    continue
                mid = path[1:-1]
                regions = [(left+mid[::-1], a), (right+mid, r-a)]
                yield from disks(parts[:k]+regions+parts[k+1:], edges|new, n+length-1)

def odd_girth(edges):
    adj = [[] for _ in range(17)]
    for u,w in edges:
        adj[u].append(w)
        adj[w].append(u)
    best = 99
    for u in range(17):
        d = [-1]*34
        d[2*u] = 0
        q = deque([2*u])
        while q:
            x = q.popleft()
            if d[x]+1 >= best:
                continue
            for w in adj[x//2]:
                y = 2*w+1-(x%2)
                if d[y] < 0:
                    d[y] = d[x]+1
                    if y == 2*u+1:
                        best = d[y]
                    q.append(y)
    return best

def canonical(faces):
    # Root on the distinguished outer square, quotient by both orientations.
    codes = []
    for sign in (1,-1):
        walks = [f[::sign] for f in [square[::-1]]+faces]
        succ = {}
        for f in walks:
            for i,u in enumerate(f):
                w,z = f[(i+1)%len(f)], f[(i+2)%len(f)]
                assert (u,w) not in succ
                succ[u,w] = (w,z)
        assert len(succ) == 40
        f = walks[0]
        for i,u in enumerate(f):
            d = (u,f[(i+1)%4])
            darts = [d]
            ids = {d:0}
            code = []
            for x in darts:
                for y in (x[::-1],succ[x]):
                    if y not in ids:
                        ids[y] = len(darts)
                        darts.append(y)
                    code.append(ids[y])
            assert len(darts) == 40
            codes.append(bytes(code))
    return min(codes)

states = ((7,56,7,56), (7,56,70,56), (7,56,7,112))
def signature(edges):
    def x(v,c): return 1+7*v+c
    with Solver(name="cadical195") as s:
        for v in range(17):
            for q in combinations(range(7),4):
                s.add_clause([-x(v,c) for c in q])
            for q in combinations(range(7),5):
                s.add_clause([x(v,c) for c in q])
        for u,w in edges:
            for c in range(7):
                s.add_clause([-x(u,c),-x(w,c)])
        sig = 0
        for j,state in enumerate(states):
            pins = [x(v,c) if state[v]>>c&1 else -x(v,c)
                    for v in range(4) for c in range(7)]
            if s.solve(assumptions=pins):
                M = set(s.get_model())
                color = [sum(1<<c for c in range(7) if x(v,c) in M) for v in range(17)]
                assert all(z.bit_count()==3 for z in color)
                assert all(not color[u]&color[w] for u,w in edges)
                assert tuple(color[:4]) == state
                sig |= 1<<j
        return sig

seen = {}
hist = Counter()
raw = eligible = 0
for faces,edges in disks([(square,4)],initial,4):
    raw += 1
    if odd_girth(edges) < 9:
        continue
    eligible += 1
    key = canonical(faces)
    if key in seen:
        continue
    sig = signature(edges)
    seen[key] = sig
    hist[sig] += 1
    if sig != 7:
        print("incomplete disk signature:",sig,faces,sorted(edges),flush=True)
print("ear decompositions, eligible, distinct unoriented embedded disks:",
      raw,eligible,len(seen))
print("three-state signatures verified directly on the 17 vertices:",sorted(hist.items()))
print("SHA256 of sorted (80-byte canonical dart code, one-byte signature):",
      sha256(b"".join(k+bytes([seen[k]]) for k in sorted(seen))).hexdigest())
```
