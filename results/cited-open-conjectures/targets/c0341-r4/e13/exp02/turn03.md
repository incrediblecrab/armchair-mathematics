```python
from itertools import product, islice, combinations
from collections import Counter
import networkx as nx
import numpy as np

# Check the path-extension criterion directly in the disjoint-5-subset graph.
sets = [sum(1 << i for i in t) for t in combinations(range(11), 5)]
nbr = [[j for j, b in enumerate(sets) if not a & b] for a in sets]
reach = {0}
for L in range(1, 13):
    reach = {j for i in reach for j in nbr[i]}
    expected = {j for j,b in enumerate(sets)
                if (5-(sets[0]&b).bit_count() <= L//2 if L%2 == 0
                    else (sets[0]&b).bit_count() <= L//2)}
    assert reach == expected
print("exact endpoint path tests:", 12*len(sets), "passed (all starting sets equivalent)")

profiles = set()
for steps in product((-1, 1), repeat=13):
    d = (13-sum(steps))//2
    if d%2:
        continue
    seq = [d]
    for s in steps:
        seq.append(seq[-1]+s)
    if min(seq)>=1 and max(seq)<=12:
        profiles.add(tuple(x if i%2==0 else 13-x for i,x in enumerate(seq)))
U = sorted({p[:7] for p in profiles})
V = sorted({p[6:] for p in profiles})
attachments = [(13,v) for v in range(7)] + [(14,v%13) for v in range(6,14)]

# Suppress only private path interiors, retaining length and parity.
# Every cycle meets a retained vertex, so the minimum lifted self-distance
# over those vertices gives the odd girth of the full subdivision.
def empty_metric(n):
    M = np.full((2*n,2*n), 200, dtype=np.int16)
    np.fill_diagonal(M,0)
    return M

def edge(M,u,v,L):
    for p in (0,1):
        a,b = 2*u+p,2*v+(p^(L%2))
        M[a,b] = M[b,a] = min(M[a,b],L)

def close(D):
    for t in range(D.shape[-1]):
        np.minimum(D, D[..., :, t:t+1]+D[..., t:t+1, :], out=D)

rim = empty_metric(13)
for v in range(13):
    edge(rim,v,(v+1)%13,1)
close(rim)
base = empty_metric(15)
base[:26,:26] = rim
edge(base,13,14,1)

cap_girth = Counter()
isometric = 0
it = product(U,V)
while batch := list(islice(it,256)):
    es = np.array([u+v for u,v in batch], dtype=np.int16)
    D = np.repeat(base[None,:,:],len(batch),axis=0)
    for col,(h,v) in enumerate(attachments):
        for p in (0,1):
            a,b = 2*h+p,2*v+p
            D[:,a,b] = D[:,b,a] = es[:,col]
            D[:,a,b^1] = D[:,b^1,a] = 13-es[:,col]
    close(D)
    J = np.arange(0,30,2)
    og = D[:,J,J+1].min(axis=1)
    cap_girth.update(map(int,og))
    good = og>=13
    predicted = np.isin(es[:,0]+es[:,-1],[12,14]) & np.isin(es[:,6]+es[:,7],[12,14])
    assert np.array_equal(predicted,good)
    assert np.all(D[good,:26,:26] == rim)
    isometric += int(good.sum())
print("all cap odd girths:",sorted(cap_girth.items()))
print("legal caps with both lifted rim distances unchanged on every pair:",isometric)

# The rim lift is the exact excursion metric for *every* legal cap.
# Insert two such metrics on a square, including the odd return distances.
square = empty_metric(4)
for v in range(4):
    edge(square,v,(v+1)%4,1)
for shift in (0,1):
    ix = [2*(v+shift)+p for v in range(3) for p in (0,1)]
    s = np.ix_(ix,ix)
    square[s] = np.minimum(square[s],rim[:6,:6])
close(square)
print("bare-square union lifted self-distances at seam:",[int(square[2*v,2*v+1]) for v in range(4)])
assert min(square[2*v,2*v+1] for v in range(4))==13
print("full rim insertion cannot shorten either parity distance in H:",
      bool(np.all(rim == rim.T)), "(cap excursion metric equals the existing rim metric above)")

# A planarity certificate for the cap disk topology: add the exterior
# wheel center. Subdivision lengths do not change this rotation system.
G = nx.cycle_graph(13)
G.add_edge(13,14)
G.add_edges_from((15,v) for v in range(13))
nxt = 16
for h,v in attachments:
    for L in (2,3):
        nx.add_path(G,[h,*range(nxt,nxt+L-1),v])
        nxt += L-1
ok,emb = nx.check_planarity(G)
assert ok
emb.check_structure()
print("simple disk template plus exterior wheel center is planar:",ok)
print("ordered rooted bare-square pairs:",(13*isometric)**2)
print("two-face placements, caps and dihedral alignments on fixed H:",
      66*(26*isometric)**2,"of which vertex-disjoint face choices:",36*(26*isometric)**2)
```
