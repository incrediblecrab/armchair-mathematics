```python
from itertools import product
from functools import cache, lru_cache
from collections import Counter, defaultdict, deque
from time import monotonic

# Generate every simple dual path, including nonmonotone paths, one stack
# layer at a time. This contains both {2,3}-step conventions.
def canon(a):
    d = {}
    return tuple(d.setdefault(x, len(d)) for x in a)

states = sorted({canon(a) for a in product(range(4), repeat=6)})
idx = {a:i for i,a in enumerate(states)}
full = (1 << len(states))-1
ext = [[(a+(c,), 1 << idx[canon(a[1:]+(c,))]) for c in range(4)]
       for a in states]

@cache
def table(m):
    pos = [i for i in range(7) if m >> i & 1]
    k = min(len(pos), 3)
    rows = []
    for row in ext:
        s = 0
        for a,b in row:
            if len({a[j] for j in pos}) >= k:
                s |= b
        rows.append(s)
    blocks = []
    for start in range(0,len(rows),8):
        u = [0]*256
        for i,b in enumerate(rows[start:start+8]):
            x = 1 << i
            u[x:2*x] = [v|b for v in u[:x]]
        blocks.append(u)
    return blocks

@lru_cache(maxsize=160000)
def advance(s,m):
    out = 0
    for block, byte in zip(table(m), s.to_bytes((len(states)+7)//8,'little')):
        out |= block[byte]
    return out

@cache
def endgood(q,r,t):
    # Three untested vertices are in slots 3,4,5. q,r,t encode their
    # surviving left neighbors at distances 3,2,1 (bits 0,1,2).
    ms = [q | ((r&4)<<2) | ((t&2)<<4), r | ((t&4)<<2), t]
    pos = [[i+k for i in range(7) if m>>i&1] for k,m in enumerate(ms)]
    assert all(0<=i<6 for js in pos for i in js)
    return sum(1<<j for j,a in enumerate(states) if
               all(len({a[i] for i in js})>=min(3,len(js)) for js in pos))

def seeds():
    for flags in product((0,1), repeat=3):
        if sum(flags)>2:
            continue
        x,y,z = flags
        yield (0,4*(1-x),2*(1-y)+4*(1-z),flags,False,int(sum(flags)==1))

@cache
def step(K):
    q,r,t,p,closed,ends = K
    res = []
    for v in range(8):
        h,a,b = (int(not (v & (1<<j))) for j in range(3))
        # Two new dual vertices A=(i,i+1,i+3), B=(i,i+2,i+3).
        # h crosses their common edge; a,b go to the future frontier.
        da,db = bool(p[0])+h+a, bool(p[1])+h+b
        e = ends + (da==1) + (db==1)
        if max(da,db)>2 or e>2 or (closed and (da or db)):
            continue
        parent = list(range(6))
        def root(x):
            while parent[x]!=x:
                x = parent[x]
            return x
        if p[0]: parent[root(p[0])] = 4
        if p[1]: parent[root(p[1])] = 5
        if h: parent[root(4)] = root(5)
        active = {root(x) for x in p if x}
        if da: active.add(root(4))
        if db: active.add(root(5))
        future = (root(p[2]), root(4) if a else 0, root(5) if b else 0)
        lost = active - set(future)
        if lost and (len(lost)>1 or any(future) or e!=2):
            continue
        d = {0:0}
        pp = tuple(d.setdefault(x,len(d)) for x in future)
        m = q | ((r&4)<<2) | ((t&2)<<4) | ((v&1)<<6)
        res.append((v,m,(r,t,v,pp,closed or bool(lost),e)))
    return tuple(res)

def finish(K):
    q,r,t,p,closed,ends = K
    degree = sum(bool(x) for x in p)
    return degree<=2 and ends+(degree==1)==2 and (closed or degree>0)

# Check the path generator, independently of color supports, against the
# direct undirected simple-dual-path enumeration from turn 1.
freq = Counter(seeds())
for n,want in enumerate([30,129,418,1171,3004,7263,16834,37809],4):
    nxt = Counter()
    for K,val in freq.items():
        for _,_,L in step(K):
            nxt[L] += val
    freq = nxt
    got = sum(v for K,v in freq.items() if finish(K))
    print("path-generator check:", n, got, flush=True)
    assert got==want

def reconstruct(word):
    flags = word[0]
    E = {(i,j) for i in range(3) for j in range(i+1,3)}
    for k,e in enumerate([(0,1),(0,2),(1,2)]):
        if flags>>k&1:
            E.remove(e)
    for j,v in enumerate(word[1:],3):
        for k in range(3):
            if v>>k&1:
                E.add((j-3+k,j))
    return sorted(E)

S0 = 1 << idx[(0,)*6]
for _ in range(3):
    S0 = advance(S0,0)

def search(seconds=200):
    # For equal structural frontiers, a smaller color support is harder.
    # All continuations act monotonically on support, even the right cap.
    antichain = defaultdict(set)
    Q = deque()
    def admit(K,s,w):
        bucket = antichain[K]
        if any(z&s==z for z in bucket):
            return
        bucket.difference_update([z for z in bucket if z&s==s])
        bucket.add(s)
        Q.append((K,s,w))
    for K in seeds():
        flags = sum(v<<i for i,v in enumerate(K[3]))
        admit(K,S0,bytes([flags]))
    now = monotonic()
    last = -1
    expanded = terminals = 0
    lowest = len(states)+1
    while Q:
        K,s,w = Q.popleft()
        if s not in antichain[K]:
            continue
        n = len(w)+2
        if n!=last:
            print("BFS n, queue, structural contexts, minimal supports, expansions, min terminal:",
                  n,len(Q),len(antichain),sum(map(len,antichain.values())),expanded,lowest,flush=True)
            last=n
        if n>=4 and finish(K):
            terminals += 1
            q = (s & endgood(*K[:3])).bit_count()
            lowest = min(lowest,q)
            if not q:
                print("EMPTY n, initial crossed flags + survival masks, surviving edges:",
                      n,list(w),reconstruct(w),flush=True)
                return
        for v,m,L in step(K):
            admit(L,advance(s,m),w+bytes([v]))
        expanded += 1
        if expanded%1024==0 and monotonic()-now>seconds:
            print("TIME BOUND: completely processed through n =",n-1,
                  "expansions",expanded,"min terminal",lowest,flush=True)
            return
    print("FIXED POINT: all finite simple dual paths, all stack lengths;",
          "expansions",expanded,"terminal checks",terminals,
          "minimal supports",sum(map(len,antichain.values())),
          "min terminal orbit support",lowest,flush=True)
search()
```
