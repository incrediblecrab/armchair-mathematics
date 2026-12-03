```python
from itertools import combinations, combinations_with_replacement, product
from functools import reduce
from operator import or_
from collections import Counter
import networkx as nx
import numpy as np
from pysat.card import CardEnc
from pysat.solvers import Minisat22

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s -= b

def closed(A):
    return [s | (1 << i) for i,s in enumerate(A)]

def rooted_pairs(A):
    n = len(A)
    V = (1 << n)-1
    N = closed(A)
    g = nx.Graph()
    g.add_nodes_from(range(n))
    g.add_edges_from((i,j) for i in range(n) for j in bits(A[i]) if j>i)
    H = {}
    for a,b in combinations_with_replacement(range(n),2):
        rem = g.subgraph(list(bits(V & ~(N[a]|N[b]))))
        h = sum(1 << v for c in nx.connected_components(rem)
                if not nx.is_chordal(rem.subgraph(c)) for v in c)
        H[a,b] = H[b,a] = h
    return H

def replies(C,r,N,H,V):
    out = {}
    for t in product(*(bits(N[c]) for c in C)):
        T = tuple(sorted(t))
        if T not in out:
            a,b,c = T
            safe = N[r] & ~(N[a]|N[b]|N[c]) & V
            out[T] = safe, safe & H[a,b] & H[a,c] & H[b,c]
    return out

pairs = list(combinations(range(5),2))
# Replace the Petersen vertices by pairs: one K2 at 01, nine independent pairs.
A = [sum(1<<j for j in range(20) if
         not set(pairs[i//2]).intersection(pairs[j//2]) or {i,j}=={0,1})
     for i in range(20)]
N = closed(A)
V = (1<<20)-1
D = tuple(2*pairs.index(p) for p in [(0,1),(2,3),(2,4),(3,4)])
H = rooted_pairs(A)
goals = []
requirements = set()
inventory = Counter()
for omit in range(4):
    C = D[:omit]+D[omit+1:]
    for r in bits(V & ~reduce(or_,(N[c] for c in C))):
        q = replies(C,r,N,H,V)
        if any(not s for s,h in q.values()):
            inventory[omit,'no safe reply in seed'] += 1
            continue
        goals.append((C,r))
        missing = {s for s,h in q.values() if not h}
        inventory[omit,'repairable starts'] += 1
        inventory[omit,'moves missing rooted reply'] += sum(not h for s,h in q.values())
        requirements.update(missing)
print("D",D,"seed inventory",sorted(inventory.items()))
assert goals
# Branch on each missing witness: substituting a C4 at any one safe reply
# supplies the SAME rooted hole for all three pairs. This is a constructive
# subsearch, not an assertion that other attachments are impossible.
clauses = [[i+1 for i in bits(s)] for s in sorted(requirements)]
print("missing-witness clauses",len(clauses),"sizes",sorted(Counter(map(len,clauses)).items()))
for budget in range(21):
    bound = CardEnc.atmost(list(range(1,21)),bound=budget,top_id=20)
    with Minisat22(bootstrap_with=clauses+bound.clauses) as sol:
        if sol.solve():
            # Deterministic lexicographically smallest sorted optimum.
            fix = []
            for v in range(1,21):
                fix.append(v if sol.solve(assumptions=fix+[v]) else -v)
            graft = [v-1 for v in fix if v>0]
            break
print("minimum shared-C4 graft set for these clauses",budget,graft,flush=True)
B = []
origin = []
groups = []
for i in range(20):
    k = 4 if i in graft else 1
    groups.append(list(range(len(origin),len(origin)+k)))
    origin.extend([i]*k)
for i,a in enumerate(origin):
    B.append(sum(1<<j for j,b in enumerate(origin)
                 if (A[a]>>b)&1 or (a==b and a in graft and (i-j)%4 in (1,3))))
n = len(B)
V = (1<<n)-1
NB = closed(B)
HB = rooted_pairs(B)
D1 = tuple(groups[i][0] for i in D)
tally = Counter()
for C,r in goals:
    C1 = tuple(groups[i][0] for i in C)
    r1 = groups[r][0]
    q = replies(C1,r1,NB,HB,V)
    assert all(h for s,h in q.values())
    tally[len(q),min(h.bit_count() for s,h in q.values())] += 1
print("n,edges,D,certified starts,(distinct moves,minimum common replies):",
      n,sum(a.bit_count() for a in B)//2,D1,len(goals),sorted(tally.items()))

counts = [0]*7
def paths(v,d,avail):
    counts[d] += 1
    if d<6:
        for j in bits(B[v]&avail):
            paths(j,d+1,avail & ~NB[v])
for i in range(n):
    paths(i,1,V^(1<<i))
print("oriented P1..P6",counts[1:],flush=True)
assert counts[6]==0

# Exact unrestricted fixed point, with one robber bitset per ordered cop triple.
U = np.uint64
words = (n+63)//64
mask64 = (1<<64)-1
nb = [[U((s>>(64*b))&mask64) for s in NB] for b in range(words)]
ns = [list(bits(s)) for s in NB]
safe = []
for b in range(words):
    z = np.array(nb[b])
    safe.append(U((V>>(64*b))&mask64) ^ (z[:,None,None]|z[None,:,None]|z[None,None,:]))
tri = tuple(np.array(list(combinations_with_replacement(range(n),3))).T)
def stats(x):
    z = [a[tri] for a in x]
    states = sum(int(t).bit_count() for w in z for t in w)
    return states,int(np.count_nonzero(reduce(np.bitwise_or,z)))
def step(x):
    out = []
    for b in range(words):
        w = np.zeros_like(safe[0])
        for r in range(n):
            if nb[b][r]:
                np.bitwise_or(w,nb[b][r],out=w,where=(x[r//64]&U(1<<(r%64)))!=0)
        for ax in range(3):
            y = np.moveaxis(w,ax,0)
            w = np.moveaxis(np.stack([np.bitwise_and.reduce(y[t],axis=0) for t in ns]),0,ax)
        out.append(safe[b]&w)
    return out
x = safe
hist = [stats(x)]
while True:
    y = step(x)
    if all(np.array_equal(a,b) for a,b in zip(x,y)):
        break
    x = y
    hist.append(stats(x))
print("unrestricted (states,nonempty multisets) to fixed point",hist)
```
