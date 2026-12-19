```python
from functools import lru_cache
from itertools import combinations
from collections import Counter

# Root the outer boundary at a directed edge, with the disk on its left.
# Read the incident 9-face from the end of that edge back to its start.
# Each gap between successive contacts is either a shared edge, or a child
# disk with a p-edge outer arc and a q-edge arc of the incident face.
# Count before filtering short nonfacial odd cycles or duplicate edges.
@lru_cache(None)
def disks(r, d):
    if not (1 <= r and 4 <= d <= 7*r+2 and (r-d) % 2 == 0):
        return 0
    if d % 2 and d < 9:
        return 0
    return gaps(r-1, d-1, 8)

@lru_cache(None)
def gaps(r, p, q):
    if min(p,q) == 0:
        return int(r == p == q == 0)
    ans = gaps(r,p-1,q-1)
    for h in range(1,r+1):
        for a in range(1,p+1):
            for b in range(1,q+1):
                n = disks(h,a+b)
                if n:
                    ans += n*gaps(r-h,p-a,q-b)
    return ans

for r in (2,4,6,8):
    print("rooted disk grammar, before global filters:", r, disks(r,4))

# Exact base stratum: every internal core path has both ends on the rim.
# A noncrossing multiset of paths has at most one diagonal direction.
# Consecutive paths in a bundle bound a 9-face, hence alternate lengths.
# With seven paths there must be a diagonal: if all are on sides, the first
# two paths on a repeated side have lengths 8,1, duplicating a rim edge.
T = [sum(1<<i for i in c) for c in combinations(range(7),3)]
rim = [(7,56,7,56), (7,56,67,56), (7,56,7,88)]
def path_ok(a,b,l):
    c = (a & b).bit_count()
    return c <= l//2 if l%2 else 3-c <= l//2

count = Counter()
for start in (0,1):
    for sides in range(16):
        # At most one extra path of length 8 parallel to each side.
        endlen = [8 if sides>>i & 1 else 1 for i in range(4)]
        n = 7-sides.bit_count()
        l = 9-endlen[start]-endlen[(start+1)%4]
        diag = [l if i%2 == 0 else 9-l for i in range(n)]
        if min(diag)<1 or diag[-1]+endlen[(start+2)%4]+endlen[(start+3)%4]!=9:
            continue
        paths = [(i,(i+1)%4,1) for i in range(4)]
        paths += [(i,(i+1)%4,8) for i in range(4) if sides>>i & 1]
        paths += [(start,start+2,v) for v in diag]
        # Independently find odd girth by BFS in the parity double cover.
        adj = [[] for _ in range(31)]
        nxt = 4
        for a,b,v in paths:
            seq = [a,*range(nxt,nxt+v-1),b]
            nxt += v-1
            for x,y in zip(seq,seq[1:]):
                adj[x].append(y); adj[y].append(x)
        assert nxt==31 and sum(map(len,adj))==76
        assert all(len(s)==len(set(s)) and i not in s for i,s in enumerate(adj))
        g = 100
        for i in range(nxt):
            queue=[2*i]; dist={2*i:0}
            for z in queue:
                if z==2*i+1:
                    g=min(g,dist[z]); break
                for y in adj[z//2]:
                    w=2*y+1-z%2
                    if w not in dist:
                        dist[w]=dist[z]+1; queue.append(w)
        if g<9:
            continue
        count["aligned_disks"]+=1
        for law in rim:
            assert all(x in T for x in law)
            assert all(path_ok(law[a],law[b],v) for a,b,v in paths)
            count["exact_extensions"]+=1
        print("rim-only core:", start, endlen, diag, "odd girth", g)
print(dict(count))
```
