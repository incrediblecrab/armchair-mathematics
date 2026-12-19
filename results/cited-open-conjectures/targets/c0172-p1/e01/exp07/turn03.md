```python
from itertools import product
from functools import cache, lru_cache
from collections import defaultdict, deque
from time import monotonic

# Independent fixed-point check: 4096 labeled suffixes, no color symmetry
# reduction, no subset pruning. Start with arbitrary padding in all six slots.
FULL = (1 << 4096) - 1
LOW = (1 << 1024) - 1
digits = [tuple((x >> (2*i)) & 3 for i in reversed(range(6)))
          for x in range(4096)]

def bitmap(indices):
    b = bytearray(512)
    for x in indices:
        b[x//8] |= 1 << (x%8)
    return int.from_bytes(b, 'little')

@cache
def filters(m):
    pos = [i for i in range(7) if m >> i & 1]
    k = min(3, len(pos))
    return tuple(bitmap(x for x,d in enumerate(digits)
                        if len({(d+(c,))[i] for i in pos}) >= k)
                 for c in range(4))

spread_masks = [(3*h, sum(((1 << h)-1) << (4*h*i)
                          for i in range(1024//h)))
                for h in (512,256,128,64,32,16,8,4,2,1)]

@lru_cache(maxsize=16384)
def spread(x):
    for shift,mask in spread_masks:
        x = (x | (x << shift)) & mask
    return x

@lru_cache(maxsize=32768)
def advance(s,m):
    out = 0
    for c,f in enumerate(filters(m)):
        a = s & f
        a |= a >> 2048
        a |= a >> 1024
        out |= spread(a & LOW) << c
    return out

@cache
def right_filter(left):
    tests = []
    for i in range(3):
        pos = [3+i-d for d in (1,2,3) if left[i] >> (3-d) & 1]
        pos += [3+j for j in range(i+1,3) if left[j] >> (3+i-j) & 1]
        tests.append(pos)
    return bitmap(x for x,d in enumerate(digits)
                  if all(len({d[i] for i in p}) >= min(3,len(p)) for p in tests))

# Frontier entries name components of selected dual edges. A pair of
# stubs in one component represents a path between them; a singleton
# represents a path from a past endpoint. Check acyclicity directly.
@cache
def join(p,done,v):
    # v=-1 adds the final triangular cap. Otherwise bits of v are
    # surviving primal edges from the three old vertices to the new one.
    if done:
        return (p,True) if v in (-1,7) else None
    adj = defaultdict(list)
    def edge(a,b):
        adj[a].append(b)
        adj[b].append(a)
    for label in set(p)-{0}:
        stubs = [i for i in range(3) if p[i]==label]
        if len(stubs)==2:
            edge(*stubs)
        else:
            assert len(stubs)==1
            edge(stubs[0],3+stubs[0])
    if v==-1:
        for i in range(3):
            if p[i]:
                edge(i,6)
    else:
        if p[0]: edge(0,6)
        if p[1]: edge(1,7)
        if p[2]: edge(2,8)
        if not v&1: edge(6,7)
        if not v&2: edge(6,9)
        if not v&4: edge(7,10)
    if any(len(z)>2 for z in adj.values()):
        return None
    unseen = set(adj)
    parts = []
    while unseen:
        u = unseen.pop()
        cc, todo = {u}, [u]
        while todo:
            for z in adj[todo.pop()]:
                if z in unseen:
                    unseen.remove(z)
                    cc.add(z)
                    todo.append(z)
        if sum(len(adj[z])==1 for z in cc)!=2:
            return None
        parts.append(cc & {8,9,10})
    if any(not a for a in parts):
        return ((0,0,0),True) if len(parts)==1 else None
    if sum(len(a)==1 for a in parts)>2:
        return None
    q = [0,0,0]
    for k,a in enumerate(sorted(parts,key=min),1):
        for i in a:
            q[i-8] = k
    return tuple(q),False

@cache
def successors(K):
    left,p,done = K
    out = []
    for v in range(8):
        new = join(p,done,v)
        if new is not None:
            incoming = left+(v,)
            m = left[0] | sum(((incoming[d] >> (3-d)) & 1) << (3+d)
                              for d in (1,2,3))
            out.append((v,(incoming[1:],*new),m))
    return out

def final(K,s):
    left,p,done = K
    z = join(p,done,-1)
    if z is not None and z[1]:
        return (s & right_filter(left)).bit_count()

def edges(w):
    out = [e for i,e in enumerate(((0,1),(0,2),(1,2))) if not w[0] >> i & 1]
    for j,v in enumerate(w[1:],3):
        out.extend((j-3+k,j) for k in range(3) if v >> k & 1)
    return sorted(out)

layer = {}
for f in range(7):
    x,y,z = p = tuple((f >> i) & 1 for i in range(3))
    K = ((0,4*(1-x),2*(1-y)+4*(1-z)),p,False)
    layer[K,FULL] = bytes([f])

def expand(layer):
    out = {}
    for (K,s),w in layer.items():
        for v,L,m in successors(K):
            out.setdefault((L,advance(s,m)), w+bytes([v]))
    return out

for n in (4,5,6):
    layer = expand(layer)
    results = []
    for (K,s),w in layer.items():
        z = final(K,s)
        if z is None:
            continue
        if not z:
            raise RuntimeError(("EMPTY", n, list(w), edges(w)))
        assert z % 4**(6-n) == 0
        results.append(z // 4**(6-n))
    print("n, distinct accepted frontier/support pairs, minimum labeled maps:",
          n, len(results), min(results), flush=True)

wheel = bytes([4,7,7])  # n=5; delete only (1,2)
w_edges = edges(wheel)
w_nbr = [[b if a==i else a for a,b in w_edges if i in (a,b)] for i in range(5)]
good = [a for a in product(range(4),repeat=5)
        if all(len({a[i] for i in p})>=min(3,len(p)) for p in w_nbr)]
print("wheel labeled, proper:", len(good), sum(all(a[i]!=a[j] for i,j in w_edges)
                                                for a in good), flush=True)
assert len(good)==96

Q = deque((K,s,w) for (K,s),w in layer.items())
seen = set(layer)
best,accepted,expanded = 4097,0,0
example = None
deep = 0
start = monotonic()
while Q:
    K,s,w = Q.popleft()
    n = len(w)+2
    z = final(K,s)
    if z is not None:
        accepted += 1
        if z < best:
            best,example = z,w
        if not z:
            print("EMPTY length, cut encoding, surviving edges:", n,list(w),edges(w))
            break
    for v,L,m in successors(K):
        t = advance(s,m)
        if (L,t) not in seen:
            seen.add((L,t))
            Q.append((L,t,w+bytes([v])))
    expanded += 1
    if n>deep:
        deep=n
        print("n, expanded, discovered, minimum labeled suffix support:",
              n,expanded,len(seen),best,flush=True)
    if expanded%1024==0 and (monotonic()-start>200 or len(seen)>150000):
        print("LIMIT; all lengths through", n-1, "checked",flush=True)
        break
else:
    print("EXACT UNPRUNED CLOSURE: pairs, accepted pairs, greatest discovery n,",
          "minimum number of distinct labeled last-six tuples:",
          expanded,accepted,deep,best,flush=True)
if example is not None:
    print("minimum witness n, cut encoding, surviving edges:",
          len(example)+2,list(example),edges(example),flush=True)
```
