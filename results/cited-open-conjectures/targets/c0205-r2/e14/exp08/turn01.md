```python
from itertools import combinations
from collections import Counter
import numpy as np

# Base labels: x_i=i, y_i=4+i. Lift label: u+8*b.
X = [(i, j) for i in range(4) for j in range(4) if j not in (i, i+1)]
Y = sorted((4+j, 4+i) for i, j in X)
F = [(i, 4+i) for i in range(3)]
H = [(4+i, j) for i, j in [(0,1),(1,1),(1,2),(2,2),(2,3),(3,3),(3,0)]]
light = X + Y + F
E = light + H
d = len(light)
assert (d, len(set(E))) == (21, 28)
N = 1 << d
LM = N-1
HM = ((1 << 7)-1) << d
print("Light arcs in low-to-high sign-bit order:", light)
print("Heavy arcs in representative order:", H)

# Each normalized heavy component is an alternating directed spanning path.
# Its source endpoint distinguishes it from its sink endpoint, fixing every
# position. An isomorphism can only exchange the two entire paths, which
# does not change any sign.
tail = [0]*256
head = [0]*256
for m in range(256):
    tail[m] = sum(1 << i for i,(u,v) in enumerate(E) if m >> u & 1)
    head[m] = sum(1 << i for i,(u,v) in enumerate(E) if m >> v & 1)

# Class 0: a cut with no crossing arc (not strongly 3-connected).
# Class j+1: a cut crossed only by the sheet-0 lift of H[j].
# Each cut imposes a Boolean cube of signings: force-one and force-zero masks.
cubes = [set() for _ in range(8)]
cut_counts = [0]*8
full = 65535
for a,b in combinations(range(16), 2):
    rest = full ^ (1 << a) ^ (1 << b)
    L = (rest-1) & rest
    while L:
        R = rest ^ L
        t0,t1 = tail[L & 255], tail[L >> 8]
        h0,h1 = head[R & 255], head[R >> 8]
        c00,c11 = t0 & h0, t1 & h1
        heavy0 = c00 & HM
        if not (c11 & HM) and not (heavy0 & (heavy0-1)):
            one = (c00 | c11) & LM
            zero = ((t0 & h1) | (t1 & h0)) & LM
            if not (one & zero):
                j = heavy0.bit_length()-d if heavy0 else 0
                cubes[j].add((one,zero))
                cut_counts[j] += 1
        L = (L-1) & rest

flags = np.zeros(N, dtype=np.uint8)
for j,cs in enumerate(cubes):
    hit = np.zeros((2,)*d, dtype=bool)
    for one,zero in cs:
        hit[tuple(1 if one >> i & 1 else 0 if zero >> i & 1 else slice(None)
                  for i in reversed(range(d)))] = True
    flags[hit.ravel()] |= np.uint8(1 << j)
print("Feasible ordered cuts by class:", cut_counts)
print("Distinct sign cubes by class:", [len(c) for c in cubes])

freq = np.bincount(flags, minlength=256)
strong_hist = [sum(int(freq[2*m]) for m in range(128) if m.bit_count()==k)
               for k in range(8)]
print("Signings:", N, "strong:", sum(strong_hist), "not strong:", N-sum(strong_hist))
print("Strong signings by number of critical heavy pairs (0..7):", strong_hist)
print("Strong signings with each heavy pair critical:",
      [sum(int(freq[2*m]) for m in range(128) if m >> i & 1) for i in range(7)])
print("All-seven endpoint tests, before strength:", int(freq[254])+int(freq[255]))

# Independent direct reachability, including zero and one deletions.
Slist = [sum(1 << v for v in S) for k in range(3) for S in combinations(range(16),k)]
assert len(Slist)==137
def reach(adj, src, allowed):
    seen = todo = 1 << src
    while todo:
        bit = todo & -todo
        todo ^= bit
        new = adj[bit.bit_length()-1] & allowed & ~seen
        todo |= new
        seen |= new
    return seen

def direct(mask):
    adj,rev = [0]*16,[0]*16
    for i,(u,v) in enumerate(E):
        for b in (0,1):
            p,q = u+8*b,v+8*(b^(mask >> i & 1))
            adj[p] |= 1 << q
            rev[q] |= 1 << p
    passed = 0
    for S in Slist:
        allowed = full ^ S
        root = (allowed & -allowed).bit_length()-1
        passed += reach(adj,root,allowed)==allowed and reach(rev,root,allowed)==allowed
    witnesses = {}
    for p in range(16):
        for q in range(16):
            if adj[p] >> q & 1:
                adj[p] ^= 1 << q
                for S in Slist:
                    if not (S & ((1 << p) | (1 << q))) and not (reach(adj,p,full^S) >> q & 1):
                        witnesses[p,q] = tuple(v for v in range(16) if S >> v & 1)
                        break
                adj[p] |= 1 << q
    pairs = [(r.bit_count(),a.bit_count()) for r,a in zip(rev,adj)]
    orbitmask = sum(1 << j for j,e in enumerate(H) if e in witnesses)
    assert (2*orbitmask + (passed != 137)) == int(flags[mask])
    assert all(((p,q) in witnesses)==((p^8,q^8) in witnesses)
               for p in range(16) for q in range(16))
    return passed,witnesses,pairs

rng = np.random.default_rng(20261202)
for mask in [0,LM,*(int(z) for z in rng.integers(0,N,size=8))]:
    direct(mask)

if any(strong_hist):
    best = max(k for k,n in enumerate(strong_hist) if n)
    lookup = np.array([not (v&1) and (v>>1).bit_count()==best for v in range(256)])
    mask = int(np.flatnonzero(lookup[flags])[0])
    passed,wit,pairs = direct(mask)
    print("Maximum critical heavy pairs:", best, "first attaining sign mask:", hex(mask))
    print("Sign-one arcs:", [e for i,e in enumerate(light) if mask >> i & 1])
    print("Degree pairs (in,out):", sorted(Counter(pairs).items()))
    print("Strong deletions passed:", passed, "/ 137; critical arcs:", len(wit), "/ 56")
    print("Sheet-0 heavy witnesses (None means removable):", [(e,wit.get(e)) for e in H])
    if best==7:
        assert len(wit)==56 and (3,3) not in pairs and passed==137
        print("Full arc certificate:", sorted(wit.items()))
```
