```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np

# Joint completions of a fixed square branch. Layer 0 is an induced
# Clebsch graph, as is layer 1. Enumerate all translation-invariant
# interfaces between them; no restriction on connector or hole sharing.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def xm(m,t):
    return sum(1 << (i^t) for i in bits(m))

gen = (1,2,4,8,15)
base = sum(1<<d for d in gen)
B = (0,1,2,3)
bb = 15
full = (1<<32)-1
perms = []
for i,j in [(0,1),(2,3),(3,4)]:
    g = list(gen)
    g[i],g[j] = g[j],g[i]
    p = []
    for x in range(16):
        y = 0
        for b in bits(x):
            y ^= g[b]
        p.append(y)
    assert {p[b] for b in B} == set(B)
    perms.append(p)
perms += [[i^t for i in range(16)] for t in (1,2,4,8)]
def act(m,p):
    return sum(1<<p[i] for i in bits(m))

# A path is stored with all neighbors of its earlier vertices forbidden.
# By translations, checking paths starting at zero suffices.
def pathdata(G,stop=False):
    count = [0]*7
    rims = set()
    def dfs(x,avail,used,k):
        count[k] += 1
        if k==6:
            return True
        if not stop and k>=3:
            for z in bits(G[x] & G[0] & ~used):
                if not G[z] & (used ^ 1 ^ (1<<x)):
                    rims.add(used | (1<<z))
        for y in bits(G[x] & avail):
            if dfs(y,avail & ~G[x],used | (1<<y),k+1) and stop:
                return True
        return False
    yes = dfs(0,full^1,1,1)
    if stop:
        return yes
    return [32*c for c in count[1:]], {xm(h,t) for h in rims for t in range(32)}

def cover(N,m):
    r = 0
    for i in bits(m):
        r |= N[i]
    return r

def exact_game(S,k):
    n = 32
    hood = [0]+list(bits(S))
    ar = np.arange(n)
    ix = np.indices((n,)*k)
    W = np.ones((n,)*k,dtype=bool)
    for z in ix:
        W &= ~np.isin(z,hood)
    slots = list(zip(*combinations(range(n+k-1),k)))
    # Canonical cop multisets relative to the robber, with repetitions.
    pos = tuple(np.asarray(z)-i for i,z in enumerate(slots))
    seq = []
    while True:
        seq.append(32*int(W[pos].sum()))
        reply = np.zeros_like(W)
        for t in hood:
            reply |= W[np.ix_(*([ar^t]*k))]
        for ax in range(k):
            nxt = reply.copy()
            for t in hood[1:]:
                nxt &= np.take(reply,ar^t,axis=ax)
            reply = nxt
        new = W & reply
        if np.array_equal(new,W):
            break
        W = new
    # Number of initial placements admitting some winning robber start.
    starts = np.zeros_like(W)
    for r in range(n):
        starts |= W[np.ix_(*([ar^r]*k))]
    return seq,int(starts[pos].sum()),len(pos[0])

seen = set()
out = Counter()
weight = Counter()
qual = []
for m in range(1<<16):
    if m in seen:
        continue
    orbit = [m]
    seen.add(m)
    for h in orbit:
        for p in perms:
            u = act(h,p)
            if u not in seen:
                orbit.append(u)
                seen.add(u)
    S = base | (m<<16)
    G = [xm(S,i) for i in range(32)]
    N = [g|1<<i for i,g in enumerate(G)]
    if not m:
        status = 'disconnected'
    elif cover(N,bb)!=full:
        status = 'marked square not dominating'
    elif pathdata(G,True):
        status = 'has P6'
    elif any(N[0]|N[i]|N[j]==full for i,j in combinations(range(1,32),2)):
        status = 'has dominating triple'
    elif not any(G[0] & G[i] for i in bits(G[0])):
        status = 'no triangle'
    else:
        pc,H = pathdata(G)
        assert not pc[-1]
        paw = False
        for i,j,k in combinations(range(1,32),3):
            s = 1 | (1<<i) | (1<<j) | (1<<k)
            if cover(N,s)==full and sorted((G[t]&s).bit_count() for t in (0,i,j,k))==[1,2,2,3]:
                paw = True
                break
        rim = any(h.bit_count()==6 and cover(N,h)==full for h in H if h&1)
        if paw or rim:
            status = 'dominating paw or C6'
        else:
            status = 'hard triangle-square branch'
            # Exact component condition for EVERY v,x,a. Translation
            # normalizes v=0. BFS is in G-N[v], not G-N[v]-N[a].
            available = full ^ N[0]
            hist = Counter()
            passed = set()
            fail = None
            for a in range(32):
                target = 0
                safe = available & ~N[a]
                for h in H:
                    if not h & ~safe:
                        target |= h
                front = reached = target
                for d in range(5):
                    hist[d] += front.bit_count()
                    front = available & cover(N,front) & ~reached
                    reached |= front
                assert not front
                passed.update((x,a) for x in bits(reached))
                for x in bits(available & ~reached):
                    hist[-1] += 1
                    if fail is None:
                        fail = (0,x,a)
                # Vacuous obligations must not eliminate an interface.
                passed.update((x,a) for x in bits(N[0]))
            qual.append((m,len(orbit),pc,Counter(h.bit_count() for h in H),
                         hist,fail,passed))
    out[status] += 1
    weight[status] += len(orbit)
assert len(seen)==65536
print('interface orbit counts',dict(out),'labeled counts',dict(weight),flush=True)

# Branch on the obligation with the fewest compatible completions in
# the remaining interface list. Survivors have actual joint witnesses.
left = qual[:]
while left:
    pool = [(x,a) for x in range(1,32) for a in range(32)]
    u = min(pool,key=lambda u:sum(u in q[-1] for q in left))
    new = [q for q in left if u in q[-1]]
    if len(new)==len(left):
        break
    print('obligation v,x,a',(0,*u),'remaining interface orbits',
          len(left),'->',len(new),flush=True)
    left = new
print('joint survivors',[(m,w) for m,w,*_ in left],flush=True)
# Also solve the closest miss exactly if no completion passed.
games = left if left else sorted(qual,key=lambda q:(q[4][-1],q[0]))[:1]
for m,w,pc,holes,hist,fail,_ in games:
    print('off-layer masks',m,list(bits(m)),'orbit',w,'oriented paths',pc,
          'holes',sorted(holes.items()),'v=0 distances',sorted(hist.items()),
          'first failure',fail,flush=True)
    S = base | (m<<16)
    for k in (2,3):
        print('exact game k=',k,exact_game(S,k),flush=True)
```
