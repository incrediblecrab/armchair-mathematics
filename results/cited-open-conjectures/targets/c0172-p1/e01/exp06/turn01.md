```python
from itertools import permutations, product
from functools import cache
from collections import Counter, deque
import numpy as np

# First search for a positive certificate: require even the intermediate
# columns to be rainbow. Failure of this restricted search is NOT a disproof.
P = list(permutations(range(4)))
# One cell: u,p on the left and v,q on the right, with p,q in the middle row.
# d=0 uses diagonal p-v; d=1 uses q-u. First k+1 guard bits are for
# successive fan faces from u to v; the final bit is for the other triangle.
cells = [(d,k,g) for d in range(2) for k in range(3)
         for g in range(1 << (k+2))]
pc = np.array([i.bit_count() for i in range(16)], dtype=np.uint8)
extras = [np.array(list(product(range(4), repeat=n)), dtype=np.uint8)
          .reshape(4**n,n).T for n in range(7)]

# Outer-row profile includes its vertical neighbor implicitly:
# 0=no other color, 1=top color, 2=bottom color, 3=missing color,
# 4=at least two other colors. Middle-row profile needs just one bit.
def outer(mask, perm):
    other = [i for i in (0,2,3) if mask & (1 << perm[i])]
    return 4 if len(other)>1 else {0:1,2:2,3:3}[other[0]] if other else 0

def le(a,b):
    return a == 0 or a == b or b == 4

def enough(a,b):
    return a == 4 or b == 4 or (a != 0 and b != 0 and a != b)

opts = list(product(range(5), range(2), range(5), range(2)))
def dominates(x,y):
    return le(y[0],x[0]) and y[1]<=x[1] and le(y[2],x[2]) and y[3]<=x[3]
above = [sum(1<<j for j,x in enumerate(opts) if i!=j and dominates(x,y))
         for i,y in enumerate(opts)]

def geometry(d,k,g):
    path = [0,*range(4,4+k),2]
    apex = (1,3)[d]
    faces = [(apex,a,b) for a,b in zip(path,path[1:])] + [(1,3,(2,0)[d])]
    adj = [set() for _ in range(4+k+g.bit_count())]
    def edge(a,b):
        adj[a].add(b); adj[b].add(a)
    w = 4+k
    for i,(a,b,c) in enumerate(faces):
        edge(a,b); edge(b,c); edge(c,a)
        if g>>i & 1:
            for t in (a,b,c): edge(w,t)
            w += 1
    return adj

def cell_options(adj,row,R):
    n = len(adj)-4
    N = 4**n
    colors = [np.full(N,c,dtype=np.uint8) for c in (row,1,R[row],R[1])]
    colors.extend(extras[n])
    bits = [np.uint8(1) << c for c in colors]
    masks = [np.bitwise_or.reduce([bits[j] for j in ne],axis=0) for ne in adj]
    ok = np.ones(N,dtype=bool)
    for i in range(4,4+n):
        ok &= pc[masks[i]] >= min(3,len(adj[i]))
    if not ok.any(): return ()
    L = tuple(range(4))
    a = np.array([outer(m,L) for m in range(16)],dtype=np.uint8)[masks[0][ok]]
    b = (masks[1][ok] & 10) != 0
    c = np.array([outer(m,R) for m in range(16)],dtype=np.uint8)[masks[2][ok]]
    e = (masks[3][ok] & ((1<<R[1]) | (1<<R[3]))) != 0
    values = np.unique(((a*2+b)*5+c)*2+e).tolist()
    support = sum(1<<i for i in values)
    return tuple(i for i in values if not (support & above[i]))

halves = {}
for cell in cells:
    adj = geometry(*cell)
    for row in (0,2):
        halves[cell,row] = [cell_options(adj,row,R) for R in P]
print("cell variants",len(cells),"half relations built",flush=True)

states = list(product(range(5),range(2),range(5)))
S = len(states)
maskS = (1<<S)-1
down = [sum(1<<i for i,(a,m,b) in enumerate(states)
            if le(a,x) and m<=z and le(b,y)) for x,z,y in states]
accept_inputs = {
    (x,z,y):sum(1<<(S*i) for i,(a,m,b) in enumerate(states)
                if enough(a,x) and (m or z) and enough(b,y))
    for x,z,y in states}
caps = [(1,0,1),(0,1,0),(2,0,2),(3,1,3)]
start = 0
end = 0
for cap in caps:
    start |= down[states.index(cap)]
    for i,(a,m,b) in enumerate(states):
        if enough(a,cap[0]) and (m or cap[1]) and enough(b,cap[2]):
            end |= 1<<i

@cache
def joined(t,b):
    x,m,r,s = opts[t]
    y,n,q,h = opts[b]
    return accept_inputs[x,m|n,y] * down[states.index((r,s|h,q))]

@cache
def combine(A,B):
    v = 0
    for a in A:
        for b in B: v |= joined(a,b)
    return v

reps = {}
for top,bot in product(cells,repeat=2):
    rel = 0
    for A,B in zip(halves[top,0],halves[bot,2]):
        rel |= combine(A,B)
    reps.setdefault(rel,(top,bot))

@cache
def rows(rel):
    return [(rel>>(i*S)) & maskS for i in range(S)]

def step(X,rel):
    r = rows(rel)
    Y = 0
    while X:
        bit = X & -X
        Y |= r[bit.bit_length()-1]
        X ^= bit
    return Y

single = Counter(bool(step(start,r)&end) for r in reps)
# Only inclusion-minimal relations need be considered for the universal
# language check: replacing a tile by a less restrictive one preserves a path.
minimal = []
for r in sorted(reps,key=int.bit_count):
    if not any((q&r)==q for q in minimal): minimal.append(r)
print("tiles",len(cells)**2,"distinct relations",len(reps),
      "single-tile acceptance (distinct relations)",dict(single),
      "inclusion-minimal relations",len(minimal),flush=True)

# Try a compact inductive certificate before exploring the support automaton.
X = start
trace = []
while True:
    Y = X
    for r in minimal: Y &= step(X,r)
    trace.append((X.bit_count(),(X&end).bit_count()))
    if X==Y: break
    X=Y
print("common invariant iterations (size, accepting)",trace,flush=True)
if X & end:
    print("ALL WORDS ACCEPT; invariant state indices",
          [i for i in range(S) if X>>i&1])
else:
    queue = deque([(start,())])
    seen = {start}
    failure = None
    while queue and failure is None and len(seen)<20000:
        X,w = queue.popleft()
        for i,r in enumerate(minimal):
            Y = step(X,r)
            if not (Y&end):
                failure = w+(i,)
                break
            if Y not in seen:
                seen.add(Y)
                queue.append((Y,w+(i,)))
    print("reachable supports examined/discovered",len(seen)-len(queue),len(seen))
    if failure is not None:
        print("RESTRICTED FAILURE (needs unrestricted check)",
              [reps[minimal[i]] for i in failure])
    elif not queue:
        print("ALL WORDS ACCEPT; reachable support sizes",
              sorted(Counter(v.bit_count() for v in seen).items()))
    else:
        print("support search limit reached")
```
