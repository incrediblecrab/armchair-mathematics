```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np
import networkx as nx
import base64, zlib, json

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def connected(H):
    seen = front = 1
    while front:
        nxt = 0
        for i in bits(front):
            nxt |= H[i]
        front = nxt & ~seen
        seen |= front
    return seen == (1 << len(H))-1

def has_p6(H):
    U = (1 << len(H))-1
    def ext(v, allowed, left):
        choices = H[v] & allowed
        if left == 1:
            return bool(choices)
        nxt = allowed & ~H[v] & ~(1 << v)
        return any(ext(w, nxt, left-1) for w in bits(choices))
    return any(ext(i, U ^ (1 << i), 5) for i in range(len(H)))

def add(H, t):
    return tuple(m | (((t >> i) & 1) << len(H)) for i,m in enumerate(H)) + (t,)

# Forbid exactly the local assignments that create an induced P6 through
# the new vertex. With a pendant root also forbid root,new,induced-P4.
def key(H, I):
    return sum(((H[i] >> j) & 1) << b
               for b,(i,j) in enumerate(combinations(I,2)))

bad5, bad4 = defaultdict(set), defaultdict(set)
for n, table in [(6,bad5), (4,bad4)]:
    for p in permutations(range(n)):
        L = [0]*n
        for i,j in zip(p,p[1:]):
            L[i] |= 1 << j
            L[j] |= 1 << i
        if n == 6:
            table[key(L,range(5))].add(L[5])
        else:
            table[key(L,range(4))].add(1 << p[0])

@lru_cache(None)
def variables(n):
    U = (1 << (1 << n))-1
    pairs = []
    for i in range(n):
        d = 1 << i
        v = ((1 << d)-1) << d
        for j in range(i+1,n):
            v |= v << (1 << j)
        pairs.append((U ^ v, v))
    return pairs

def sieve(H, live, rooted=False, require_last=False):
    n = len(H)
    V = variables(n)
    for s,tab in ([(4,bad4),(5,bad5)] if rooted else [(5,bad5)]):
        for I in combinations(range(n),s):
            if require_last and I[-1] != n-1:
                continue
            for pat in tab.get(key(H,I), ()):
                rem = live
                for j,i in enumerate(I):
                    rem &= V[i][(pat >> j) & 1]
                live ^= rem
            if not live:
                return 0
    return live

# Two mobile cops. Robber vertices are the first r vertices; omitted exits
# are guarded by a third, stationary cop when the one-entrance game is used.
def two_win(H,r):
    n = len(H)
    U = (1 << r)-1
    N = [m | (1 << i) for i,m in enumerate(H)]
    moves = [list(bits(m)) for m in N]
    a = np.array([m & U for m in N],dtype=np.int32)
    W = a[:,None] | a[None,:]
    if np.any(W == U):
        return True
    while True:
        reply = np.zeros_like(W)
        for i in range(r):
            m = N[i] & U
            reply |= ((W & m) == m).astype(np.int32) << i
        x = np.stack([np.bitwise_or.reduce(reply[I,:], axis=0) for I in moves])
        y = np.stack([np.bitwise_or.reduce(x[:,I], axis=1) for I in moves],axis=1)
        W1 = W | y
        # The cops may choose their initial positions. Equivalently they
        # can walk there from a common start while the fixed guard stays.
        if np.any(W1 == U):
            return True
        if np.array_equal(W1,W):
            return False
        W = W1

def graph(H):
    G = nx.Graph()
    G.add_nodes_from(range(len(H)))
    G.add_edges_from((i,j) for i,m in enumerate(H) for j in bits(m) if i<j)
    return G

def type555(G):
    for p in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter():
        if all(p[i] != i and p[p[p[p[p[i]]]]] == i for i in G):
            return True
    return False

pair = list(combinations(range(6),2))
P = list(permutations(range(6)))
action = [tuple(pair.index(tuple(sorted((p[i],p[j])))) for i,j in pair) for p in P]
K = tuple(sum(1 << j for j,t in enumerate(pair) if not set(s)&set(t)) for s in pair)
assert not has_p6(K) and not two_win(K,15)
U = (1 << 15)-1
buckets = defaultdict(list)
cat = []
stage = defaultdict(Counter)

@lru_cache(maxsize=4096)
def wins(H):
    return two_win(H,len(H))

def submit(H, src, known_free):
    c = stage[src]
    c["submitted"] += 1
    d = tuple(m.bit_count() for m in H)
    if max(d) not in (6,7) or sum(d)>90 or not connected(H):
        return
    c["degree_edges_connected"] += 1
    if not known_free and has_p6(H):
        return
    c["also_P6free"] += 1
    if wins(H):
        return
    c["also_resistant"] += 1
    sig = tuple(sorted((d[i],tuple(sorted(d[j] for j in bits(m)))) for i,m in enumerate(H)))
    G = graph(H)
    for k in buckets[sig]:
        if nx.is_isomorphic(G,cat[k][1]):
            cat[k][2].add(src)
            return
    buckets[sig].append(len(cat))
    cat.append((H,G,{src}))

def tab(p):
    t = [0]*(1 << len(p))
    for m in range(1,len(t)):
        b = m & -m
        t[m] = t[m^b] | (1 << p[b.bit_length()-1])
    return t

# Toggle every edge/nonedge across red and blue, leaving neutral pairs
# untouched. Orbit reduction uses S6 and chooses red no larger than blue.
tabs = [(tab(p[:8]),tab(p[8:])) for p in action]
def image(t,m):
    return t[0][m&255] | t[1][m>>8]

submit(K,"toggle",False)
seenR = {0}
for R in range(1,U+1):
    if R in seenR or R.bit_count()>7:
        continue
    orbit = [image(t,R) for t in tabs]
    seenR.update(orbit)
    stab = [t for t,x in zip(tabs,orbit) if x==R]
    rest = U^R
    B = rest
    seenB = set()
    while B:
        if B.bit_count()>=R.bit_count() and B not in seenB:
            seenB.update(image(t,B) for t in stab)
            H = tuple(m ^ (B if R>>i&1 else R if B>>i&1 else 0)
                      for i,m in enumerate(K))
            submit(H,"toggle",False)
        B = (B-1)&rest
print("toggle",dict(stage["toggle"]),flush=True)

# Delete two pair-vertices. Enumerate all arbitrary attachments of both
# replacements, including both choices of the edge between them.
for b,src in [(pair.index((0,2)),"replace_intersecting"),
              (pair.index((2,3)),"replace_disjoint")]:
    keep = [i for i in range(15) if i not in (0,b)]
    C = tuple(sum(((K[i]>>j)&1)<<k for k,j in enumerate(keep)) for i in keep)
    group = [tuple(keep.index(p[i]) for i in keep) for p in action if {p[0],p[b]}=={0,b}]
    group = [tab(p) for p in group]
    D = sieve(C,sum(1<<t for t in range(8192) if t.bit_count()<=7))
    lifted = D | (D << 8192)
    seen = set()
    rep = 0
    for t in bits(D):
        if t in seen:
            continue
        seen.update(p[t] for p in group)
        rep += 1
        H0 = add(C,t)
        live = sieve(H0,lifted,require_last=True)
        for s in bits(live):
            if s.bit_count()<=7 and t.bit_count()+(s>>13)<=7:
                submit(add(H0,s),src,True)
    print(src,"first attachments/orbits",D.bit_count(),rep,dict(stage[src]),flush=True)

print("distinct resistant classes by generators",dict(Counter(tuple(sorted(x[2])) for x in cat)),flush=True)
rows = Counter()
survivors = []
for H,G,src in cat:
    e = G.number_of_edges()
    if type555(G):
        rows[(e,"previously_excluded_555")] += 1
        continue
    rows[(e,"open")] += 1
    cap = [7-m.bit_count() for m in H]
    limit = min(6,sum(cap)-12)
    opts = sum(1<<t for t in range(1,1<<15) if 2<=t.bit_count()<=limit
               and all(cap[i] for i in bits(t)))
    legal = list(bits(sieve(H,opts,rooted=True)))
    live = []
    for t in legal:
        E = add(add(H,t),1<<15)
        assert not has_p6(E)
        if not two_win(E,15):
            live.append(t)
    rows[(e,"legal_footprints")] += len(legal)
    rows[(e,"one_entrance_resistant_footprints")] += len(live)
    rows[(e,"residuals_with_one")] += bool(live)
    def pack(lo,chosen):
        if len(chosen)==7:
            return tuple(chosen)
        for j in range(lo,len(live)):
            vs = list(bits(live[j]))
            if all(cap[v] for v in vs):
                for v in vs:
                    cap[v] -= 1
                ans = pack(j,chosen+[live[j]])
                for v in vs:
                    cap[v] += 1
                if ans is not None:
                    return ans
        return None
    witness = pack(0,[])
    if witness is not None:
        rows[(e,"capacity_pack_seven")] += 1
        survivors.append([H,live,witness])
print("edge-stratified totals",sorted(rows.items()))
print("distinct open residuals passing seven-entrance capacity and individual play",len(survivors))
if survivors:
    print("b85/zlib/json [adjacency masks, surviving footprints, example pack]",
          base64.b85encode(zlib.compress(json.dumps(survivors).encode(),9)).decode())
```
