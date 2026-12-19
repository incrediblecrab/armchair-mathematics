```python
from itertools import product, combinations
from collections import Counter

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def group(q):
    V = list(product(range(3), range(3), range(3), range(q)))
    I = {v:i for i,v in enumerate(V)}
    M = [[I[(a+x)%3,(b+y)%3,(c+z+a*y)%3,(d+w)%q]
          for x,y,z,w in V] for a,b,c,d in V]
    inv = [r.index(0) for r in M]
    u = I[1,0,0,0]
    unseen = set(range(1,len(V)))
    blocks = []
    while unseen:
        b = {min(unseen)}
        while True:
            nxt = b | {inv[x] for x in b}
            if q == 2:
                nxt |= {M[M[u][x]][inv[u]] for x in b}
            if nxt == b:
                break
            b = nxt
        assert b <= unseen
        unseen -= b
        blocks.append(b)
    def graph(mask):
        S = set().union(*(b for i,b in enumerate(blocks) if mask >> i & 1))
        N = [sum(1 << row[s] for s in S) for row in M]
        C = [s | (1 << i) for i,s in enumerate(N)]
        return S,N,C
    return V,blocks,graph

V,blocks,graph = group(1)
S,N,C = graph(1173)
allv = (1 << len(V))-1
print("order 27, mask 1173, S represented by elements and their inverses:",
      [V[min(b)][:3] for b in blocks if b <= S])
# Independent chord test: require exactly the previous vertex among prefix neighbours.
counts = Counter()
def extend(path, used):
    counts[len(path)] += 1
    if len(path) == 6:
        return
    v = path[-1]
    for w in bits(N[v] & ~used):
        if N[w] & used == (1 << v):
            extend(path+(w,), used | (1 << w))
extend((0,),1)
dom = (0,1,2)
assert (C[0] | C[1] | C[2]) == allv
# Every initial pair has a safe robber start; left-translate one cop to 0.
initial_min = min((allv & ~(C[0] | C[x])).bit_count() for x in range(len(V)))
# Translate the robber to 0. Both cops begin outside N[0]. Their possible
# new positions range independently over the union of those cops' closed neighbourhoods.
dest = 0
for x in bits(allv & ~C[0]):
    dest |= C[x]
assert not dest & 1
reply_min = min((C[0] & ~(C[x] | C[y])).bit_count()
                for x in bits(dest) for y in bits(dest))
assert initial_min > 0 and reply_min > 0 and counts[5] > 0 and counts[6] == 0
print("rooted ordered induced path counts, orders 1..6:",[counts[k] for k in range(1,7)])
print("dominating triple:",[V[i][:3] for i in dom],
      "minimum safe starts:",initial_min,"minimum safe replies:",reply_min)

reps = [(5456,3),(5458,3),(10572,3),(10928,3),(11592,1),(13648,3),
        (20496,1),(20498,1),(20528,3),(20530,3),(20656,3),(20658,3),
        (20820,3),(21168,1),(21840,1)]
V,blocks,graph = group(2)
full = (1 << len(V))-1
hist = Counter()
for mask,mult in reps:
    S,N,C = graph(mask)
    assert all(C[0] | C[x] | C[y] != full for x,y in combinations(range(1,54),2))
    D = next(((0,x,y,z) for x,y,z in combinations(range(1,54),3)
              if C[0] | C[x] | C[y] | C[z] == full),None)
    hist[4 if D else ">=5"] += mult
    if mask == 20496:
        assert S == {i for i,(_,b,_,d) in enumerate(V) if b != 0 and d == 1}
        print("mask 20496: S exactly b!=0 and d=1; dominating set:",D)
print("exact domination filter refinement for the 35 masks:",dict(hist))
```
