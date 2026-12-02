```python
from functools import cache
from collections import Counter
import base64, struct, time
import numpy as np
import networkx as nx

start = time.monotonic()
D = [(a,b) for a in range(12) for b in range(a+2,12) if (a,b) != (0,11)]
bit = {d:1<<i for i,d in enumerate(D)}
def chord(a,b):
    return bit.get(tuple(sorted((a,b))), 0)

@cache
def triang(a,b):
    if b-a <= 2:
        return (0,)
    return tuple(x | y | chord(a,c) | chord(c,b)
                 for c in range(a+1,b) for x in triang(a,c) for y in triang(c,b))

T = set(triang(0,11))
assert len(D) == 54 and len(T) == 16796 and all(x.bit_count()==9 for x in T)
rotbit = [chord((a+1)%12,(b+1)%12) for a,b in D]
def rotate(x):
    y = 0
    while x:
        b = x & -x
        y |= rotbit[b.bit_length()-1]
        x ^= b
    return y

orbits = []
seen = set()
for x in sorted(T):
    if x in seen:
        continue
    o = [x]
    y = rotate(x)
    while y != x:
        o.append(y)
        y = rotate(y)
    assert not seen.intersection(o)
    seen.update(o)
    orbits.append(tuple(o))
assert seen == T and len(orbits) == 1424

ear = chord(1,11)
ears = sum(chord((i-1)%12,(i+1)%12) for i in range(12))
q = [sum(bool(x & ear) for x in o) for o in orbits]
e = [(o[0] & ears).bit_count() for o in orbits]
assert sum(q)==4862 and all(12*q[i] == len(o)*e[i] for i,o in enumerate(orbits))
N = len(orbits)
fan = next(i for i,o in enumerate(orbits) if sum(chord(0,b) for b in range(2,11)) in o)

def shift(m,t,L):
    t %= L
    return ((m<<t) | (m>>(L-t))) & ((1<<L)-1)

canon = {L:[min(shift(m,t,L) for t in range(L)) for m in range(1<<L)]
         for L in {len(o) for o in orbits}}
sig = [(len(o),sum(1<<k for k in range(1,len(o)) if o[0]&o[k]),q[i])
       for i,o in enumerate(orbits)]

@cache
def local(L,h):
    adj = [shift(h,t,L) for t in range(L)]
    omega = [0]*(1<<L)
    shapes = []
    for m in range(1,1<<L):
        b = m & -m
        t = b.bit_length()-1
        rest = m ^ b
        omega[m] = max(omega[rest], 1+omega[rest & adj[t]])
        s = m.bit_count()
        if omega[m] == s and canon[L][m] == m:
            shapes.append((s,tuple(t for t in range(L) if (m>>t)&1)))
    shapes.sort(reverse=True)
    return omega,shapes

marked = {i for i,(L,h,qi) in enumerate(sig) if local(L,h)[0][-1] > qi}
assert fan in marked
print("orbits by length", sorted(Counter(map(len,orbits)).items()),
      "marked",len(marked),"fan index",fan)
print("singleton (q,maximum):count",
      sorted(Counter((qi,local(L,h)[0][-1]) for L,h,qi in sig).items()), flush=True)

@cache
def tight(A,B,m):
    L,h,qa = A
    K,g,qb = B
    oa,shapes = local(L,h)
    ob,_ = local(K,g)
    limit = qa+qb
    if max(oa[-1],ob[-1]) > limit:
        return False
    rows = [shift(m,t,K) for t in range(L)]
    for s,indices in shapes:
        if s+ob[-1] <= limit:
            break
        common = (1<<K)-1
        for t in indices:
            common &= rows[t]
        if s+ob[common] > limit:
            return False
    return True

A = np.zeros((N,12),dtype=np.uint64)
for j,o in enumerate(orbits):
    A[j,:len(o)] = o
powers = np.array([1<<k for k in range(12)],dtype=np.uint16)
neighbors = [[] for _ in range(N)]
done = set()
tests = 0
for i in [fan]+sorted(marked-{fan}):
    cross = ((A & np.uint64(orbits[i][0])) != 0).astype(np.uint16) @ powers
    for j in range(N):
        if i==j or j in done:
            continue
        tests += 1
        B = sig[j]
        if tight(sig[i],B,canon[B[0]][int(cross[j])]):
            neighbors[i].append(j)
            neighbors[j].append(i)
    done.add(i)
    if i == fan:
        print("fan partners",len(neighbors[i]),"by (length,ears,q)",
              sorted(Counter((len(orbits[j]),e[j],q[j]) for j in neighbors[i]).items()),
              flush=True)
isolated = sorted(i for i in marked if not neighbors[i])
upper = len(marked)-len(isolated)
print("pairs tested",tests,"tight edges",sum(map(len,neighbors))//2,
      "isolated marked",len(isolated),"first",isolated[:20],
      "seconds",round(time.monotonic()-start,2),flush=True)

order = sorted(marked,key=lambda i:(len(neighbors[i]),i))
def score(M):
    return sum(int(i in marked)+int(j in marked) for i,j in M)
M = []
used = set()
for i in order:
    if i in used:
        continue
    j = min((j for j in neighbors[i] if j not in used),
            key=lambda j:(j not in marked,len(neighbors[j]),j),default=None)
    if j is not None:
        M.append((i,j))
        used.update((i,j))
print("greedy weight",score(M),"upper",upper,flush=True)

# Attaining 'upper' proves optimality even on the full graph. Otherwise
# enlarge the search graph, ending with every positive-weight edge.
for cap in (8,32,N):
    if score(M)==upper:
        break
    G = nx.Graph()
    def add(i,j):
        G.add_edge(i,j,weight=int(i in marked)+int(j in marked))
    for i,j in M:
        add(i,j)
    for i in order:
        ns = sorted(neighbors[i],key=lambda j:(len(neighbors[j]),(j*1009+i*137)%N,j))
        for flag in (False,True):
            for j in [j for j in ns if (j in marked)==flag][:cap]:
                add(i,j)
    M = sorted(tuple(sorted(p)) for p in nx.max_weight_matching(G))
    print("matching cap",cap,"edges",G.number_of_edges(),"weight",score(M),flush=True)

# Independent verifier: no rotation symmetry, lookup tables, or circulant adjacency.
def find_clique(xs,k):
    if k==0:
        return ()
    for t in range(len(xs)-k+1):
        x = xs[t]
        ys = [y for y in xs[t+1:] if x&y]
        if len(ys)>=k-1:
            w = find_clique(ys,k-1)
            if w is not None:
                return (x,)+w
    return None

M = sorted(tuple(sorted(p)) for p in M)
used = {i for p in M for i in p}
assert len(used)==2*len(M)
single = [i for i in range(N) if i not in used]
for i,j in M:
    assert find_clique(orbits[i]+orbits[j],q[i]+q[j]+1) is None
for i in single:
    assert (find_clique(orbits[i],q[i]+1) is not None) == (i in marked)
print("verified matching weight",score(M),"uncovered marked",sorted(marked-set(used)))
print("single q:count",sorted(Counter(q[i] for i in single).items()))
print("pair q:count",sorted(Counter(q[i]+q[j] for i,j in M).items()))

if isolated:
    i = fan if fan in isolated else isolated[0]
    gaps = Counter()
    for j in range(N):
        if i==j:
            continue
        xs = orbits[i]+orbits[j]
        k = q[i]+q[j]+1
        w = find_clique(xs,k)
        assert w is not None and len(set(w))==k
        assert all(x&y for t,x in enumerate(w) for y in w[t+1:])
        while find_clique(xs,k+1) is not None:
            k += 1
        gaps[k-q[i]-q[j]] += 1
    print("independent isolated obstruction",i,"representative",orbits[i][0],
          "chords",[d for d in D if bit[d]&orbits[i][0]],
          "pair maximum minus benchmark:count",sorted(gaps.items()))
elif score(M)==len(marked):
    print("verified unrestricted maximum",sum(q))
if score(M)==len(marked):
    print("pair indices, sorted, uint16 little-endian pairs, base64:",
          base64.b64encode(b''.join(struct.pack('<HH',i,j) for i,j in M)).decode())
```
