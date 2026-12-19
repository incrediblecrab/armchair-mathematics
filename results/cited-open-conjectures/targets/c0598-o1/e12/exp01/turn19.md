```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter

D = (1, 2, 4, 8, 15)
g = [sum(1 << (i ^ d) for d in D) for i in range(16)]
M = [13971,14691,218793,88486,811833,1271194,158357,4746441,30651,14979894,
     13735274,62102117,92052678,311076441,60270934,10795895,3964323484,
     627951980,542236142,101379805]

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

for j,t in enumerate(M,16):
    assert 0 <= t < 1 << j
    for i in bits(t):
        g[i] |= 1 << j
    g.append(t)
n = len(g)
F = (1 << n)-1
N = [m | (1 << i) for i,m in enumerate(g)]

def union(rows,s):
    z = 0
    for i in bits(s):
        z |= rows[i]
    return z

def components(s):
    while s:
        f = c = s & -s
        while f:
            f = union(g,f) & s & ~c
            c |= f
        yield c
        s ^= c

# Compact independent certificates for the exact unrestricted game.
# From a safe start at r, m is a possible cop destination iff some
# old cop position in N[m] was outside N[r]. Cop positions may coincide.
opening = Counter((F & ~(N[i]|N[j])).bit_count()
                  for i,j in combinations_with_replacement(range(n),2))
reply = Counter()
for r in range(n):
    reachable = [m for m in range(n) if N[m] & ~N[r]]
    for i,j in combinations_with_replacement(reachable,2):
        reply[(N[r] & ~(N[i]|N[j])).bit_count()] += 1
print('two cops: min safe starts',min(opening),'min safe replies after ANY legal cop move',
      min(reply),'opening/reply histograms',sorted(opening.items()),sorted(reply.items()))
assert min(opening)>0 and min(reply)>0

# Look for a short certificate a reader can verify without running a game solver.
# If after the first move N[r] is fully covered, every robber reply loses.
triples = sorted(((F & ~(N[i]|N[j]|N[k])).bit_count(),(i,j,k))
                 for i,j,k in combinations_with_replacement(range(n),3))
for _,C in triples:
    safe = F & ~union(N,sum(1 << j for j in set(C)))
    remaining = safe
    policy = []
    for A in product(*(bits(N[i]) for i in C)):
        covered = N[A[0]]|N[A[1]]|N[A[2]]
        forced = sum(1 << r for r in bits(remaining) if not N[r] & ~covered)
        if forced:
            policy.append((tuple(bits(forced)),A))
            remaining ^= forced
        if not remaining:
            break
    if not remaining:
        print('three-cop opening',C,'initial safe robber vertices',list(bits(safe)),
              'first moves covering every reply (robber vertices, cop destinations)',policy,
              flush=True)
        break

# Resolve the precise gap between "D-N[a] contains a hole" and
# "a robber somewhere in D can evade a third, mobile cop with v,a parked".
# The mobile cop moves in the ENTIRE graph. S[m] consists of robber vertices
# from which evasion is indefinite with initial mobile-cop position m.
def solve_parked(v,a):
    live = F & ~(N[v]|N[a])
    W = [live & ~N[m] for m in range(n)]
    seq = []
    while True:
        seq.append(sum(s.bit_count() for s in W))
        possible_reply = [union(N,s) for s in W]
        new = W.copy()
        for m in range(n):
            for j in bits(N[m]):
                new[m] &= possible_reply[j]
        if new == W:
            return W,seq
        W = new

def chordal(s):
    while s:
        for i in bits(s):
            m = g[i] & s
            if all(not m & ~N[j] for j in bits(m)):
                s ^= 1 << i
                break
        else:
            return False
    return True

pair_counts, ob_counts, dist_counts, eff = Counter(),Counter(),Counter(),Counter()
sample = {}
for v in range(n):
    for a in range(v,n):
        W,seq = solve_parked(v,a)
        live = F & ~(N[v]|N[a])
        evasive = 0
        for c in components(live):
            sz = [bool(m & c) for m in W]
            # In a connected host the cop can redeploy to any start,
            # while the robber cannot change its safe component.
            assert all(sz) == any(sz)
            if all(sz):
                assert not chordal(c)
                evasive |= c
            eff[('chordal' if chordal(c) else 'has hole',all(sz))] += 1
        pair_counts[('evadable' if evasive else 'mobile wins',len(seq)-1)] += 1
        sample.setdefault(bool(evasive),(v,a,list(bits(live)),seq))
        for v1,a1 in ([(v,a)] if v==a else [(v,a),(a,v)]):
            for c in components(F & ~N[v1]):
                residual = c & ~N[a1]
                assert not chordal(residual)
                stronger = bool(c & evasive)
                ob_counts[stronger] += c.bit_count()
                if not stronger:
                    dist_counts[-1] += c.bit_count()
                    continue
                f = seen = c & evasive
                d = 0
                while f:
                    dist_counts[d] += f.bit_count()
                    f = c & union(g,f) & ~seen
                    seen |= f
                    d += 1
                assert seen==c and d<=5
print('unordered parked pairs by outcome and strict elimination rounds',sorted(pair_counts.items()))
print('residual components: (chordality, evasion possible) -> count',dict(eff))
print('ordered rooted obligations with a nonchordal residual: all',sum(ob_counts.values()),
      'with an actually evasive residual component',ob_counts[True],
      'without one',ob_counts[False],'distance to such component',sorted(dist_counts.items()))
print('representative parked pairs (v,a,safe vertices,state counts)',sample,flush=True)
```
