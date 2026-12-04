```python
import os, pickle, tempfile, time
from collections import Counter

source = r'''
from itertools import combinations_with_replacement, product
from functools import reduce
from operator import and_, or_

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(A,m):
    return tuple(x | (((m>>i)&1)<<len(A)) for i,x in enumerate(A))+(m,)

def arms(A):
    paths = [[(0,0,0)]] + [[] for _ in range(5)]
    def walk(v,U,blocked,head,d):
        paths[d].append((U,head,blocked))
        if d < 5:
            for w in bits(A[v] & ~blocked_before[0] & ~U):
                old = blocked_before[0]
                blocked_before[0] = blocked
                walk(w,U|1<<w,blocked|A[w],head,d+1)
                blocked_before[0] = old
    for v in range(len(A)):
        blocked_before = [0]
        walk(v,1<<v,A[v],1<<v,1)
    def patterns(total):
        return {(u|v,h,k) for j in range(total+1)
                for u,h,nu in paths[j] for v,k,nv in paths[total-j]
                if not (u|nu)&v}
    return {(t,h|k) for t,h,k in patterns(5)}, patterns(4)

def board(A,sides,complete=False, allowed=None):
    n = len(A)
    one,two = arms(A)
    B = sides[0]|sides[1]
    masks = [m for m in range(1<<n) if (not complete or m&B)
             and (allowed is None or allowed(m))
             and not any(m&t==h for t,h in one)]
    ids = list(range(n,n+len(masks)))
    contacts = [sum(1<<i for i,m in zip(ids,masks) if m>>v&1) for v in range(n)]
    ext = ((1<<len(masks))-1)<<n
    cube_cache = {}
    def cube(t,h):
        key = (t,h)
        if key not in cube_cache:
            y = ext
            for v in bits(t):
                y &= contacts[v] if h>>v&1 else ~contacts[v]
            cube_cache[key] = y
        return cube_cache[key]
    forbidden = [0]*(n+len(masks))
    for t,h,k in two:
        enemies = cube(t,k)
        if enemies:
            for i in bits(cube(t,h)):
                forbidden[i] |= enemies
    adj = [a|1<<v|contacts[v] for v,a in enumerate(A)]
    adj.extend(m | (ext & ~forbidden[i]) for i,m in zip(ids,masks))
    available = (1<<len(adj))-1
    if not complete:
        possible_B = sum(1<<i for i,m in zip(ids,masks)
                         if any(m&s==s for s in sides))
        for i,m in zip(ids,masks):
            if not m&B and not adj[i]&possible_B:
                available ^= 1<<i
    return masks,adj,available

def game(A,sides,complete=False,allowed=None,limit=100,full=False,record=False):
    n = len(A)
    masks,adj,valid = board(A,sides,complete,allowed)
    C = list(combinations_with_replacement(range(n),3))
    lookup = {c:i for i,c in enumerate(C)}
    safe = [valid & ~(adj[x]|adj[y]|adj[z]) for x,y,z in C]
    W = safe[:]
    start = min((w.bit_count(),c) for c,w in zip(C,W))
    ranks = []
    closed = [tuple(bits(a|1<<i)) for i,a in enumerate(A)]
    moves = None
    for depth in range(limit+1):
        ranks.append((sum(x.bit_count() for x in W),sum(not x for x in W)))
        if not any(W) or (not full and ranks[-1][1]) or depth == limit:
            break
        if moves is None:
            moves = [tuple(sorted({lookup[tuple(sorted(d))] for d in
                           product(closed[x],closed[y],closed[z])},key=lambda i:safe[i].bit_count()))
                     for x,y,z in C]
        def back(w):
            out = 0
            for r in bits(w):
                out |= adj[r]
                if out & valid == valid:
                    break
            return out
        cache = {w:back(w) for w in set(W)}
        pre = [cache[w] for w in W]
        def step(i,w):
            for j in moves[i]:
                w &= pre[j]
                if not w:
                    break
            return w
        V = [step(i,w) for i,w in enumerate(W)]
        if V == W:
            break
        W = V
    best = min((w.bit_count(),c) for c,w in zip(C,W))
    return (len(masks),start,best,ranks,(C,W,masks,adj,valid) if record else None)
'''
with tempfile.NamedTemporaryFile(mode="w",prefix="biclique-hole-game-",suffix=".py",delete=False) as f:
    f.write(source)
    libpath=f.name
exec(source)
catalog_path="/tmp/biclique-hole-catalog-9jpzsbxa.pickle"
with open(catalog_path,"rb") as f:
    data=pickle.load(f)
print("game helper:",libpath,flush=True)

# Independent check of both the single-mask filter and exterior move edges.
from itertools import permutations
def direct(A):
    def extend(v,used,blocked,d):
        if d==6: return True
        return any(extend(w,used|1<<w,blocked|A[v],d+1)
                   for w in bits(A[v]&~(used|blocked)))
    return any(extend(v,1<<v,0,1) for v in range(len(A)))
c,ass,ee,A,sides,w=data[4][0]
ms,adj,valid=board(A,sides)
assert set(ms)=={m for m in range(1<<len(A)) if not direct(add(A,m))}
for i,m in enumerate(ms):
    X=add(A,m)
    for j,k in enumerate(ms):
        assert bool(adj[len(A)+i]>>(len(A)+j)&1) != direct(add(X,k|1<<len(X)-1))
print("one-/two-vertex extension checks passed:",len(ms),len(ms)**2,flush=True)

t=time.monotonic()
for h in (4,5,6):
    hist=Counter()
    first_stuck=None
    for c,ass,ee,A,sides,w in data[h]:
        m,start,best,ranks,_=game(A,sides,complete=True)
        status=len(ranks)-1 if best[0]==0 else "fixed point"
        hist[len(c),status]+=1
        if best[0] and first_stuck is None:
            first_stuck=(c,ass,ee,m,start,best,ranks)
        if time.monotonic()-t>215: break
    print("C",h,"assuming entire biclique named; counts by (cover size,horizon),",
          "horizon 0 = capture on first turn:",dict(hist),
          "first stuck:",first_stuck,"elapsed",round(time.monotonic()-t,1),flush=True)
    if time.monotonic()-t>215: break
```
