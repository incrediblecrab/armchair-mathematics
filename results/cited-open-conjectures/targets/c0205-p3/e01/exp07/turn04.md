```python
from itertools import combinations
from collections import Counter, deque
from random import Random

V = tuple(range(8))
O, I = (0,1,2), (3,4,5)
cap = (140,69,138,176,97,82,56,71)
rng = Random(378291)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def chain(n, middle, ports):
    il, ol, ir, or_ = ports  # incoming/outgoing on the left, then on the right
    N = 8*(n+2)
    g, h = [0]*N, [0]*N
    def add(u,v):
        assert u != v and not (g[u] >> v & 1)
        g[u] |= 1<<v
        h[v] |= 1<<u
    for u in V:
        for v in bits(cap[u]):
            add(u,v)
            add(N-8+v,N-8+u)
    for i in range(1,n+1):
        for u in V:
            for v in bits(middle[u]):
                add(8*i+u,8*i+v)
    for i in range(n+1):
        for u,v in zip(O if i==0 else or_, O if i==n else il):
            add(8*i+u,8*(i+1)+v)
        for u,v in zip(I if i==n else ol, I if i==0 else ir):
            add(8*(i+1)+u,8*i+v)
    return g,h

def reach(g,u,ban):
    q = seen = 1<<u
    while q:
        b = q & -q
        x = g[b.bit_length()-1] & ~(seen|ban)
        seen |= x
        q = (q^b)|x
    return seen

def path(g,u,v,ban):
    # Return the internal-vertex mask of one shortest bypass, or None.
    q = deque([u])
    unseen = ~(ban | (1<<u))
    pred = {}
    while q:
        w = q.popleft()
        new = g[w] & unseen
        if new >> v & 1:
            mask = 0
            while w != u:
                mask |= 1<<w
                w = pred[w]
            return mask
        unseen ^= new
        for z in bits(new):
            pred[z] = w
            q.append(z)
    return None

def separator(g,h,u,v):
    # Called with uv absent. Any separator must meet the first path.
    # After removing a vertex of that path, it must meet the next path too.
    if g[u].bit_count() <= 2:
        return g[u]
    if h[v].bit_count() <= 2:
        return h[v]
    P = path(g,u,v,0)
    if P is None:
        return 0
    for a in bits(P):
        A = 1<<a
        Q = path(g,u,v,A)
        if Q is None:
            return A
        for b in bits(Q):
            S = A | (1<<b)
            if path(g,u,v,S) is None:
                return S
    return None

def damage(g,h,u,v):
    g[u] ^= 1<<v
    h[v] ^= 1<<u

def check3(g,h):
    N = len(g)
    full = (1<<N)-1
    passed = 0
    for k in range(3):
        for Z in combinations(range(N),k):
            ban = sum(1<<a for a in Z)
            alive = full^ban
            root = (alive&-alive).bit_length()-1
            if reach(g,root,ban)!=alive or reach(h,root,ban)!=alive:
                return passed,Z
            passed += 1
    return passed,None

def audit(g,h):
    N = len(g)
    bad = [[] for _ in range(N//8)]
    cert = 0
    for u in range(N):
        for v in bits(g[u]):
            damage(g,h,u,v)
            S = separator(g,h,u,v)
            if S is None:
                assert u//8 == v//8
                bad[u//8].append((u%8,v%8))
            else:
                assert S.bit_count()<=2 and not S & ((1<<u)|(1<<v))
                assert not (reach(g,u,S)>>v&1)
                cert += 1
            damage(g,h,u,v)
    return cert,bad

# Optimize only the middle mask and ports. The independently certified
# cap obstruction remains even if a middle bag costs no redundant arcs.
dense = tuple(255^(1<<u) for u in V)
best = None
hist = Counter()
for trial in range(2400):
    if trial%3==0:
        X = rng.sample(V,4)
        Y = sorted(set(V)-set(X))
        ports = tuple(tuple(rng.sample(G,3)) for G in (Y,X,Y,X))
    else:
        ports = tuple(tuple(rng.sample(V,3)) for _ in range(4))
    g,h = chain(1,dense,ports)
    edges = [(8+u,8+v) for u in V for v in V if u!=v]
    rng.shuffle(edges)
    for u,v in edges:
        damage(g,h,u,v)
        if (min(g[u].bit_count(),h[v].bit_count())<3 or
            max(g[u].bit_count(),h[u].bit_count())<4 or
            max(g[v].bit_count(),h[v].bit_count())<4 or
            separator(g,h,u,v) is not None):
            damage(g,h,u,v)
    middle = tuple((g[8+u]>>8)&255 for u in V)
    if reach(middle,0,0)!=255 or reach(tuple((h[8+u]>>8)&255 for u in V),0,0)!=255:
        continue
    score = 0
    for u,v in edges:
        if g[u]>>v&1:
            damage(g,h,u,v)
            score += separator(g,h,u,v) is None
            damage(g,h,u,v)
    hist[score] += 1
    if best is None or score<best[0]:
        assert check3(g,h)==(301,None)
        best = score,middle,ports
        if score==0:
            break

score,middle,ports = best
print("middle search trials",trial+1,"scores among intact-strong masks",sorted(hist.items()))
print("left cap rows",cap,"right cap transpose","cap ports",O,I)
print("middle rows",middle,"ports (inL,outL,inR,outR)",ports,flush=True)
for n in range(12):
    g,h = chain(n,middle,ports)
    joint = [sum(g[v].bit_count()==h[v].bit_count()==3 for v in range(a,a+8))
             for a in range(0,len(g),8)]
    if n:
        assert len(set(joint[1:-1]))==1
    print("n",n,"joint counts",joint,end=" ")
    if sum(joint):
        print("discarded")
        continue
    count,failed = check3(g,h)
    if failed is not None:
        print("failed strong connectivity at",failed)
        continue
    cert,bad = audit(g,h)
    num_arcs = sum(row.bit_count() for row in g)
    assert cert+sum(map(len,bad))==num_arcs
    print("strong deletion sets",count,"arcs",num_arcs,"certified critical",cert,
          "three-bypass internal arcs per bag",list(map(len,bad)),flush=True)
    if n<=1:
        print("three-bypass arcs, bag-local labels",bad)
```
