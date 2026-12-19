```python
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from math import comb, factorial, gcd
import networkx as nx

# Independent census audit using Burnside's lemma, with no BFS generation,
# canonical labeling, cubic-base catalogue, or triangle-lift assumption.
# A state records (permutation-cycle length, outstanding degree per vertex).
@cache
def fixed(state):
    if not state:
        return 1
    if sum(a*d for a,d in state) % 2:
        return 0
    a,d = state[-1]
    rest = list(state[:-1])

    def external(start, left):
        if not left:
            return fixed(tuple(sorted((k,h) for k,h in rest if h)))
        total = 0
        for j in range(start,len(rest)):
            k,h = rest[j]
            g = gcd(a,k)
            # Each selected edge orbit contributes k/g at each vertex
            # of the pivot cycle and a/g at each vertex of cycle j.
            u,v = k//g,a//g
            for t in range(1,1+min(g,left//u,h//v)):
                rest[j] = (k,h-t*v)
                total += comb(g,t)*external(j+1,left-t*u)
                rest[j] = (k,h)
        return total

    ans = 0
    # Internal orbits have degree two, except the unique antipodal
    # orbit in an even cycle, which has degree one.
    pairs = (a-1)//2
    for antipodal in range(1+(a%2==0)):
        for t in range(1+min(pairs,(d-antipodal)//2)):
            ans += comb(pairs,t)*external(0,d-antipodal-2*t)
    return ans

def partitions(n,low=1):
    if n==0:
        yield ()
    for k in range(low,n+1):
        for tail in partitions(n-k,k):
            yield (k,)+tail

def burnside(n,rooted):
    m = n-int(rooted)
    M = factorial(m)
    total = 0
    for p in partitions(m):
        z = 1
        for k,r in Counter(p).items():
            z *= k**r*factorial(r)
        s = tuple(sorted([(k,3) for k in p]+([(1,2)] if rooted else [])))
        total += (M//z)*fixed(s)
    assert total%M == 0
    return total//M

all_cubic = {n:burnside(n,False) for n in range(0,23,2)}
connected = {}
expected = {1:0,3:0,5:1,7:4,9:19,11:114,13:839,15:7618,
            17:83134,19:1059165,21:15337962,23:247499216}
for n in range(1,24,2):
    all_rooted = burnside(n,True)
    # The unique degree-two vertex distinguishes its whole connected
    # component. Everything left over is an arbitrary cubic graph.
    disconnected = sum(x*all_cubic[n-j] for j,x in connected.items())
    connected[n] = all_rooted-disconnected
    print("order",n,"all",all_rooted,"disconnected",disconnected,
          "connected",connected[n],"difference from tested census",
          connected[n]-expected[n],flush=True)
assert connected == expected
print("independent total",sum(connected.values()),"DP states",fixed.cache_info().currsize)

# Replay an actual order-23 certificate from turn 1 and lift just that
# witness to a full, unrestricted order-70 hub coloring.
B = [(0,10),(0,11),(0,19),(1,7),(1,11),(1,12),(2,10),(2,13),(2,17),
     (3,6),(3,10),(3,13),(4,5),(4,13),(4,18),(5,15),(5,16),(6,7),
     (6,17),(7,9),(8,9),(8,15),(8,18),(9,15),(11,14),(12,14),
     (12,17),(14,16),(16,18),(19,20),(19,21),(20,21),(20,22),(21,22)]
n,r = 23,22
stub = (r,n)
H = sorted(B+[stub])
base = dict(zip(H,map(int,"51243113420150413011321002010013102"),strict=True))

def metrics(colors):
    G = nx.Graph()
    G.add_edges_from(colors)
    L = nx.line_graph(G)
    D = {tuple(sorted(e)): {tuple(sorted(f)):d for f,d in ds.items()}
         for e,ds in nx.all_pairs_shortest_path_length(L)}
    sizes,mins = [],[]
    for c in range(6):
        F = [e for e in colors if colors[e]==c]
        sizes.append(len(F))
        mins.append(min((D[e][f] for e,f in combinations(F,2)),default=float("inf")))
        assert mins[-1] >= 2+int(c>=2)
    return sizes,mins

print("order-23 stubbed witness sizes/minimum distances",metrics(base))
assert base[stub]==2
arms = [e for e in B if r in e]
incident = {base[e] for e in arms}
targets = (0,1,2) if incident-{0,1} else (2,3,4)
hubword = {}
for k,target in enumerate(targets):
    local = dict(base)
    if target<2:
        local[stub] = min({0,1}-incident)
    for ordinary in permutations((0,1)):
        for strong in permutations((2,3,4,5)):
            p = ordinary+strong
            if p[local[stub]] != target:
                continue
            if {p[local[e]] for e in arms} & {c for c in targets if c>=2 and c!=target}:
                continue
            break
        else:
            continue
        break
    else:
        raise AssertionError("no compatible permutation")
    for a,b in B:
        hubword[k*n+a,k*n+b] = p[local[a,b]]
    hubword[k*n+r,3*n] = target
G = nx.Graph()
G.add_edges_from(hubword)
assert nx.is_connected(G) and len(G)==70 and set(dict(G.degree()).values())=={3}
print("hub colors",targets,"edges",len(hubword),"sizes/minimum distances",metrics(hubword))
print("hub witness on lexicographically sorted edges:",
      "".join(str(hubword[e]) for e in sorted(hubword)))
```
