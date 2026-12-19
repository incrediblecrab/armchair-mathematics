```python
import numpy as np
from collections import Counter

edges = [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(2,7)]
J = [1,2,3,4,5,7]  # zero-based
G = 2*np.eye(8, dtype=np.int16)
adj = [[] for _ in range(8)]
for i,j in edges:
    G[i,j] = G[j,i] = -1
    adj[i].append(j)
    adj[j].append(i)

# Root vectors are in the simple-root basis; orbit weights use Dynkin labels.
units = [tuple(int(i==j) for i in range(8)) for j in range(8)]
roots = set(units)
queue = list(units)
for u in queue:
    for i,k in enumerate(G @ u):
        h = list(u)
        h[i] -= int(k)
        h = tuple(h)
        if h not in roots:
            roots.add(h)
            queue.append(h)
pos = sorted((u for u in roots if min(u)>=0), key=lambda u:(sum(u),u))
assert len(roots)==240 and len(pos)==120
allroots = pos + [tuple(-x for x in u) for u in pos]
rid = {u:i for i,u in enumerate(allroots)}
U = np.array(allroots,dtype=np.int16)
si = [rid[u] for u in units]
perm = np.empty((120,240),dtype=np.uint8)
for r in range(120):
    reflected = U - (U @ G @ U[r])[:,None]*U[r]
    perm[r] = [rid[tuple(h)] for h in reflected]

lam = (1,0,0,0,0,0,1,0)
weights, ids = [lam], {lam:0}
parent, gen, length, support, steps = [-1], [-1], [0], [0], []
for a,u in enumerate(weights):
    row = []
    for i,k in enumerate(u):
        h = list(u)
        h[i] = -k
        for j in adj[i]:
            h[j] += k
        h = tuple(h)
        c = ids.get(h)
        if c is None:
            c = len(weights)
            ids[h] = c
            weights.append(h)
            parent.append(a)
            gen.append(i)
            length.append(length[a]+1)
            support.append(support[a] | (1<<i))
        row.append(c)
    steps.append(row)
N = len(weights)
assert N==30240 and max(length)==90
L = np.array(length,dtype=np.int16)
support = np.array(support)
S = np.array(steps,dtype=np.uint16).T
ix = np.arange(N)

# D[r,a] indexes the coset of r*a; it is NOT used as a substitute for r*a
# when deciding neighbor eligibility.
D = np.empty((120,N),dtype=np.uint16)
for r,beta in enumerate(pos):
    if r in si:
        D[r] = S[si.index(r)]
    else:
        i = next(i for i in range(8) if (G @ beta)[i]>0)
        p = int(perm[si[i],r])
        assert p<r
        D[r] = S[i,D[p,S[i]]]
    assert np.array_equal(D[r,D[r]],ix)

# Actual root images under the minimal representative, using its BFS word.
img = np.empty((N,120),dtype=np.uint8)
img[0] = np.arange(120)
for a in range(1,N):
    img[a] = perm[si[gen[a]],img[parent[a]]]
assert np.array_equal((img>=120).sum(axis=1),L)
imgJ = img[:,[si[j] for j in J]]
assert (imgJ<120).all()
inverted = np.empty((N,120),dtype=bool)
inverted[ix[:,None],img%120] = img>=120

has1 = (support & 1)!=0
has7 = (support & 64)!=0
valid = has1 & has7
degree = valid[D].sum(axis=0)
n1 = (~has1[D]).sum(axis=0)
n7 = (~has7[D]).sum(axis=0)
assert (n1[valid]<=1).all() and (n7[valid]<=1).all()
assert (degree[valid]>=118).all()
zero = valid & (degree==118)
positive = valid & (degree>118)
collision = valid & (degree==119) & (n1==1) & (n7==1)
C = list(map(int,np.flatnonzero(collision)))
assert set(C)=={int(D[r,0]) for r,beta in enumerate(pos) if beta[0] and beta[6]}

down = np.empty((120,N),dtype=bool)
covers = np.empty_like(down)
for r in range(120):
    minimal = (perm[r,imgJ]<120).all(axis=1)
    c = D[r]
    assert np.array_equal((L[c]<L)[minimal],inverted[:,r][minimal])
    down[r] = minimal & inverted[:,r] & valid & valid[c]
    covers[r] = down[r] & (L[c]+1==L)

# Bruhat order on W^J is graded by ambient length. Propagate witnesses over
# actual Bruhat covers between minimal representatives, not weak-order edges.
cmask = [0]*N
for k,b in enumerate(C):
    cmask[b] = 1<<k
witness = np.where(positive,ix,-1)
for a in np.flatnonzero(valid):
    for c in D[covers[:,a],a]:
        cmask[a] |= cmask[c]
        if witness[a]<0 and witness[c]>=0:
            witness[a] = witness[c]

# Independently verify b<=a for every collision b and every a by the subword
# criterion: greedily strip a left descent of b while reading a's reduced word.
strip = np.where(L[S]<L,S,ix[None,:]).astype(np.uint16)
below = np.empty((N,len(C)),dtype=np.uint16)
below[0] = C
# For a=s_i*p the subword test starts at strip_i(b), then reads p.
# Evaluate for all a simultaneously for each possible stripped starting state.
needed = set(C)
todo = list(C)
for b in todo:
    for c in strip[:,b]:
        c = int(c)
        if c not in needed:
            needed.add(c)
            todo.append(c)
states = np.array(sorted(needed),dtype=np.uint16)
local = {int(b):k for k,b in enumerate(states)}
cs = [local[b] for b in C]
trans = np.array([[local[int(c)] for c in strip[i,states]] for i in range(8)])
# Group by starting b to avoid storing an N-by-|needed| integer table.
layer_a = [np.flatnonzero(L==k) for k in range(int(L.max())+1)]
parents = np.array(parent)
gens = np.array(gen)
prev = (states==0)[None,:]
for lev,aa in enumerate(layer_a):
    if lev:
        pp = np.searchsorted(layer_a[lev-1], parents[aa])
        curr = prev[pp[:,None], trans[gens[aa]]]
    else:
        curr = prev
    below[aa] = curr[:,cs]
    prev = curr
for k,b in enumerate(C):
    assert np.array_equal(below[:,k],[(m>>k)&1 for m in cmask])

P = np.flatnonzero(zero & (witness>=0))
K = [int(a) for a in P if cmask[a]]
pn = (down & positive[D]).sum(axis=0)
cn = (down & collision[D]).sum(axis=0)
pc = (covers & positive[D]).sum(axis=0)
ps = (down[si] & positive[D[si]]).sum(axis=0)
def hist(values):
    return dict(sorted(Counter(map(int,values)).items()))
print("minimal, valid, valid degrees, collisions:",N,int(valid.sum()),hist(degree[valid]),len(C))
print("zero with any positive witness, with collision witness, (a,b) collision pairs:",
      len(P),len(K),sum(cmask[a].bit_count() for a in K))
print("positive eligible neighbors per collision-witness a:",hist(pn[K]))
pairhist = Counter()
for a in K:
    pairhist[int(pn[a])] += cmask[a].bit_count()
print("same histogram weighted by distinct (a,b):",dict(sorted(pairhist.items())))
print("collision-witness a with no collision neighbor / no positive cover / no positive simple:",
      *(sum(int(h[a]==0) for a in K) for h in (cn,pc,ps)))
print("all positive-witness a, positive eligible neighbor histogram:",hist(pn[P]))
bad = [int(a) for a in P if pn[a]==0]
print("failures: all, collision:",len(bad),sum(bool(cmask[a]) for a in bad))

def word(a):
    s = []
    while a:
        s.append(str(gen[a]+1))
        a = parent[a]
    return ''.join(s) or 'e'
def blockers(a):
    return tuple([pos[r] for r in np.flatnonzero(~h[D[:,a]])] for h in (has1,has7))
def describe(a):
    m = cmask[a]
    b = C[(m & -m).bit_length()-1] if m else int(witness[a])
    print("a,b words left to right:",word(a),word(b))
    print("lengths a,b; degrees x,z; blockers at a,b:",
          length[a],length[b],int(degree[a]),int(degree[b]),blockers(a),blockers(b))
    print("eligible neighbor degrees:",hist(degree[D[down[:,a],a]]))
    for r in np.flatnonzero(down[:,a]):
        c = int(D[r,a])
        if bad or positive[c]:
            print("neighbor(root, word for ra, degree):",pos[r],word(c),int(degree[c]))
if bad:
    describe(min(bad,key=lambda a:(not bool(cmask[a]),length[a],a)))
elif K:
    describe(min(K,key=lambda a:(pn[a],cn[a]!=0,length[a],a)))
```
