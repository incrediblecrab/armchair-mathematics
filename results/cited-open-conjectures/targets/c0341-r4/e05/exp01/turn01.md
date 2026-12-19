```python
from collections import Counter, deque
from fractions import Fraction
from functools import cache
import networkx as nx
import numpy as np

# Core IDs: seam 0..3, then (a,b,c,d,e,f) in each cap, in the
# research log's order (ring 1 columns 1,2,3; ring 2 columns 1,2,3).
H = nx.Graph()
paths, faces, names = [], [], []
nxt = 16

def path(u, v, length):
    global nxt
    p = [u, *range(nxt, nxt + length - 1), v]
    nxt += length - 1
    paths.append(p)
    H.add_edges_from(zip(p, p[1:]))
    return p

for j in range(4):
    path(j, (j+1) % 4, 1)
for h in range(2):
    s, t, u, v = [(j+h) % 4 for j in range(4)]
    a,b,c,d,e,f = range(4+6*h, 10+6*h)
    for x,y in [(u,a),(u,b),(a,d),(b,d),(d,e),(d,f),(e,c),(f,c)]:
        path(x,y,1)
    P, Q, T = path(a,b,11), path(e,f,11), path(c,s,7)
    faces += [P+[u], P+[d], Q+[d], Q+[c],
              [s,t,u,a,d,e,c]+T[1:-1], [s,v,u,b,d,f,c]+T[1:-1]]
    names += [f"{h}:{name}" for name in ("Pu","Pd","Qd","Qc","left","right")]

def edges(F):
    return list(zip(F, F[1:]+F[:1]))

assert (len(H), H.number_of_edges(), len(faces)) == (68,78,12)
assert all(len(set(F)) == len(F) == 13 for F in faces)
inc = Counter(tuple(sorted(edge)) for F in faces for edge in edges(F))
assert set(inc) == {tuple(sorted(edge)) for edge in H.edges} and set(inc.values()) == {2}
# Connected vertex links check that these polygons form a closed surface.
for v in H:
    link = nx.MultiGraph()
    for F in faces:
        if v in F:
            i = F.index(v)
            link.add_edge(F[i-1], F[(i+1)%13])
    assert nx.is_connected(link) and all(z == 2 for _,z in link.degree())
assert len(H)-len(inc)+len(faces) == 2

def odd_girth(G):
    D = nx.Graph()
    for a,b in G.edges:
        for i in (0,1):
            D.add_edge((a,i),(b,1-i))
    return min(nx.shortest_path_length(D,(v,0),(v,1)) for v in G)

print("H: vertices, edges, faces, odd girth:", len(H), len(inc), len(faces), odd_girth(H))

# Exact obstruction to ONE common invariant law. Every nonempty mask
# contains a cyclic 100, and no mask contains more than six ones.
masks = [m for m in range(1<<13) if not m & ((m<<1) | (m>>12))]
def count100(m):
    return sum(((m>>i)&1) and not ((m>>((i+1)%13))&1) and not ((m>>((i+2)%13))&1)
               for i in range(13))
ratio = min(Fraction(count100(m),m.bit_count()) for m in masks if m)
assert len(masks) == 521 and all(6*count100(m) >= m.bit_count() for m in masks)
# Each opposite pair of the square seam occurs at distance 2 on a face.
assert all(any(any({F[i], F[(i+2)%13]} == pair for i in range(13)) for F in faces)
           for pair in ({0,2},{1,3}))
p = Fraction(5,11)
# Under invariance q=P(100)>=ratio*p. On the square the two opposite-pair
# unions are disjoint, and each has probability p+q, hence 2(p+q)<=1.
print("common law: masks, min #100/size, lower q, square upper q:",
      len(masks), ratio, ratio*p, (1-2*p)/2)
assert ratio*p > (1-2*p)/2

# Compute alpha(H | face mask) exactly by deletion/contraction on bitsets.
N = [sum(1<<w for w in H[v]) for v in range(len(H))]
ALL = (1<<len(H))-1
@cache
def alpha(V):
    if not V:
        return 0
    z = V
    best, high = 0, -1
    while z:
        b = z & -z
        z ^= b
        v = b.bit_length()-1
        deg = (N[v]&V).bit_count()
        if deg <= 1:
            return 1+alpha(V & ~(b|N[v]))
        if deg > high:
            best, high = v, deg
    b = 1<<best
    return max(alpha(V^b), 1+alpha(V & ~(b|N[best])))

def conditional(F):
    outside = ALL ^ sum(1<<v for v in F)
    ans = []
    for m in masks:
        available = outside
        z = m
        while z:
            b = z & -z
            z ^= b
            available &= ~N[F[b.bit_length()-1]]
        ans.append(m.bit_count()+alpha(available))
    return np.array(ans, dtype=int)

A = [conditional(F) for F in faces]
print("alpha(H):", alpha(ALL), flush=True)
assert all(max(a) == alpha(ALL) for a in A)
index = {m:i for i,m in enumerate(masks)}
size = np.array([m.bit_count() for m in masks])
twists = {}
for r in range(13):
    for eps in (1,-1):
        perm = [(r+eps*i)%13 for i in range(13)]
        twists[r,eps] = np.array([index[sum(1<<perm[i] for i in range(13) if m&(1<<i))]
                                  for m in masks])
unit = Counter()
for x in A:
    for y in A:
        for perm in twists.values():
            unit[int(max(x+y[perm]-size))] += 1
print("exact alpha(double) histogram, ordered faces and twists:", sorted(unit.items()), flush=True)

# Exact fractional seam feasibility via a stronger certificate: extend
# actual C11 labels, then assign label h the five-set h+{0,2,4,6,8}.
# Every C13 -> C11 walk has one exceptional edge up to target reflection.
K, FULL = 11, (1<<11)-1
def rot(x,k):
    k %= K
    return ((x<<k)|(x>>(K-k))) & FULL

supports = {}
for L in {len(P)-1 for P in paths}:
    deltas = set(range(-L,L+1,2))
    table = []
    for dom in range(FULL+1):
        out = 0
        for delta in deltas:
            out |= rot(dom,delta)
        table.append(out)
    supports[L] = table
adj = [[] for _ in range(16)]
for P in paths:
    a,b,L = P[0],P[-1],len(P)-1
    adj[a].append((b,L))
    adj[b].append((a,L))

def solve(dom):
    queue = deque(range(16))
    while queue:
        v = queue.popleft()
        for w,L in adj[v]:
            new = dom[w] & supports[L][dom[v]]
            if not new:
                return None
            if new != dom[w]:
                dom[w] = new
                queue.append(w)
    rem = [v for v in range(16) if dom[v].bit_count()>1]
    if not rem:
        return [s.bit_length()-1 for s in dom]
    v = min(rem, key=lambda x:(dom[x].bit_count(),-len(adj[x])))
    z = dom[v]
    while z:
        b = z & -z
        z ^= b
        trial = dom[:]
        trial[v] = b
        ans = solve(trial)
        if ans is not None:
            return ans
    return None

def extension(F, defect):
    bc = {}
    h = 0
    for i,v in enumerate(F):
        bc[v] = h
        h = (h + (-1 if i == defect else 1)) % K
    assert h == 0
    dom = [1<<bc[v] if v in bc else FULL for v in range(16)]
    core = solve(dom)
    if core is None:
        return None
    label = dict(enumerate(core))
    for P in paths:
        a,b,L = P[0],P[-1],len(P)-1
        if any(v in bc for v in P[1:-1]):
            assert all(v in bc for v in P)
            label.update({v:bc[v] for v in P[1:-1]})
        else:
            plus = next(t for t in range(L+1) if (label[a]+2*t-L)%K == label[b])
            for i,v in enumerate(P[1:-1],1):
                label[v] = (label[a]+2*min(i,plus)-i)%K
    assert all(label[v] == w for v,w in bc.items())
    assert all((label[a]-label[b])%K in (1,10) for a,b in H.edges)
    return label

solutions = [{j:lab for j in range(13) if (lab:=extension(F,j)) is not None} for F in faces]
print("extendible exceptional edge indices per face:",
      [(name,sorted(s)) for name,s in zip(names,solutions)], flush=True)

sets = [sum(1<<((h+i)%K) for i in (0,2,4,6,8)) for h in range(K)]
matches = Counter()
for i,F in enumerate(faces):
    for l,G in enumerate(faces):
        for r,eps in twists:
            choices = [(j,(r+eps*j-int(eps<0))%13) for j in solutions[i]
                       if (r+eps*j-int(eps<0))%13 in solutions[l]]
            matches[len(choices)] += 1
            if choices:
                j,k = choices[0]
                X,Y = solutions[i][j],solutions[l][k]
                shift = (X[F[0]]-eps*Y[G[r]])%K
                Z = {v:(eps*h+shift)%K for v,h in Y.items()}
                assert all(X[F[t]] == Z[G[(r+eps*t)%13]] for t in range(13))
                assert all(not (sets[X[a]] & sets[X[b]]) and not (sets[Z[a]] & sets[Z[b]])
                           for a,b in H.edges)
print("matched defect counts per ordered gluing:", sorted(matches.items()))
print("verified (11:5) double colorings:", sum(matches.values())-matches[0], "/", 12*12*26)
```
