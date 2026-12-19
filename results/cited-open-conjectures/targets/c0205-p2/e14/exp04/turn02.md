```python
from itertools import combinations
from collections import Counter
from math import factorial
import numpy as np

A = [57344,10304,20520,36880,45064,18692,9218,35584,
     1664,1472,833,4258,28,67,39,25]
V = 65535

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def mask(it):
    return sum(1 << i for i in it)

def transpose(a):
    return [mask(u for u in range(16) if a[u] >> v & 1) for v in range(16)]

P = mask(u for u in range(16) if A[u].bit_count() > 3)
Q = mask(v for v,b in enumerate(transpose(A)) if b.bit_count() > 3)
assert P ^ Q == V and not P & Q
H = [(u,v) for u in bits(P) for v in bits(A[u] & Q)]
T = [(q,p) for q in bits(Q) for p in bits(A[q] & P)]
assert (len(H),len(T)) == (18,10)
fixed = A.copy()
for u,v in H+T:
    fixed[u] ^= 1 << v

# Exactly three vertex-disjoint reverse arcs must remain.
ret = [mask(js) for js in combinations(range(10),3)
       if len({T[j][0] for j in js}) == len({T[j][1] for j in js}) == 3]
finalused = {1023 ^ r for r in ret}
extend = {s for s in range(1024) if any(s & f == s for f in finalused)}

# Enumerate the seed's entire collection of heavy perfect matchings.
pverts = list(bits(P))
pms = []
def pmatch(d,cols,edges):
    if d == 8:
        pms.append(edges)
        return
    for i,(u,v) in enumerate(H):
        if u == pverts[d] and not (cols >> v & 1):
            pmatch(d+1,cols | (1 << v),edges | (1 << i))
pmatch(0,0,0)

def forest(keep):
    parent = list(range(16))
    def root(x):
        while parent[x] != x:
            x = parent[x]
        return x
    for i in keep:
        u,v = H[i]
        a,b = root(u),root(v)
        if a == b:
            return False
        parent[a] = b
    return True

# In a strong final graph a sole-heavy cut has L subset P or R subset Q:
# if both low sides are nonempty, their two expansion bounds consume at
# least |L|+|R|+6 slots, but only 16+3 are available (3 low-low arcs).
# On an all-high side of size 1 or 2, the five entries per row of I+A
# (or per column) cannot have a unique heavy entry and union size <= t+3.
left,right = [],[]
nb = [0]*65536
for L in range(1,V):
    b = L & -L
    nb[L] = nb[L ^ b] | fixed[b.bit_length()-1]
    boundary = nb[L] & ~L
    room = 2-boundary.bit_count()
    if room < 0:
        continue
    rest = V ^ (L | boundary)
    for t in range(room+1):
        for extra in combinations(bits(rest),t):
            R = rest ^ mask(extra)
            if ((not L & Q and L.bit_count() >= 3 and R) or
                (not R & P and R.bit_count() >= 3)):
                left.append(L)
                right.append(R)

ll,rr = np.array(left,dtype=np.uint32),np.array(right,dtype=np.uint32)
M = (1 << len(left))-1
def crossing(u,v):
    arr = ((ll >> u) & (rr >> v) & 1).astype(np.uint8)
    return int.from_bytes(np.packbits(arr,bitorder="little").tobytes(),"little")

hc = [crossing(u,v) for u,v in H]
choices = []
for u,v in H:
    row = []
    for j,(q,p) in enumerate(T):
        if u == p or q == v or A[u] >> p & 1 or A[q] >> v & 1:
            continue
        new = (1 << (16*u+p)) | (1 << (16*q+v))
        ok = M ^ (crossing(u,p) | crossing(q,v))
        row.append((1 << j,new,ok,j))
    choices.append(row)

# A necessary cut filter: jointly repair all deleted heavy arcs at EACH
# single vertex, respecting distinct reverse arcs and distinct additions.
# Choices at different vertices are not assumed compatible until the DFS.
incident = [mask(i for i,e in enumerate(H) if u in e) for u in range(16)]
local = {0:M}
def local_ok(sub):
    if sub not in local:
        order = sorted(bits(sub),key=lambda i:len(choices[i]))
        def go(d,used,added,allowed):
            if d == len(order):
                return allowed
            out = 0
            for b,new,ok,j in choices[order[d]]:
                if not (b & used or new & added) and (used | b) in extend:
                    out |= go(d+1,used | b,added | new,allowed & ok)
            return out
        local[sub] = go(0,0,0,M)
    return local[sub]

raw = forests = admissible = 0
hist0,hist1 = Counter(),Counter()
survivors = []
for deleted in combinations(range(18),7):
    dm = mask(deleted)
    keep = list(bits(((1 << 18)-1) ^ dm))
    raw += 1
    if not forest(keep):
        continue
    forests += 1
    if any(not (m & dm) for m in pms):
        continue
    admissible += 1
    zero,one = M,0
    for i in keep:
        f = hc[i]
        one = (one & ~f) | (zero & f)
        zero &= ~f
    ws = [one & hc[i] for i in keep]
    hist0[sum(bool(w) for w in ws)] += 1
    allow = M
    for inc in incident:
        allow &= local_ok(inc & dm)
    ws = [w & allow for w in ws]
    n = sum(bool(w) for w in ws)
    hist1[n] += 1
    if n == 11:
        survivors.append((deleted,sorted(ws,key=int.bit_count)))

print("seven switches: raw heavy deletions",raw,"forests",forests,
      "seed heavy perfect matchings",len(pms),"forests without PM",admissible,
      "disjoint retained triples",len(ret),"raw pairings after support filters",
      admissible*len(ret)*factorial(7),flush=True)
print("fixed-compatible all-high cuts",len(left),
      "potentially witnessed heavy arcs per support before local repairs",sorted(hist0.items()),
      "after local repairs",sorted(hist1.items()),"full-coverage supports",len(survivors),
      flush=True)

Ss = [mask(s) for t in range(3) for s in combinations(range(16),t)]
assert len(Ss) == 137
def reach(a,u,live):
    seen = todo = 1 << u
    while todo:
        b = todo & -todo
        todo ^= b
        add = a[b.bit_length()-1] & live & ~seen
        todo |= add
        seen |= add
    return seen

def certify(a):
    back = transpose(a)
    for S in Ss:
        live = V ^ S
        u = (live & -live).bit_length()-1
        if reach(a,u,live) != live or reach(back,u,live) != live:
            return False
    cert = []
    for u in range(16):
        for v in bits(a[u]):
            a[u] ^= 1 << v
            w = None
            for S in Ss:
                if S & ((1 << u) | (1 << v)):
                    continue
                L = reach(a,u,V ^ S)
                if not L >> v & 1:
                    w = (u,v,L,S,V ^ (S | L))
                    break
            a[u] ^= 1 << v
            assert w is not None, (a,u,v)
            _,_,L,S,R = w
            assert [(x,y) for x in bits(L) for y in bits(a[x] & R)] == [(u,v)]
            cert.append(w)
    assert len(cert) == 56
    print("COUNTEREXAMPLE k=3; outgoing masks",a,"(out,in)",
          sorted(Counter((a[u].bit_count(),back[u].bit_count())
                         for u in range(16)).items()),
          "137/137 strong; (tail,head,L,S,R) certificates",cert,flush=True)
    return True

nodes = [0]*8
full = good = 0
for deleted,ws in survivors:
    order = sorted(deleted,key=lambda i:len(choices[i]))
    path = []
    def dfs(d,used,added,allowed):
        global full,good
        nodes[d] += 1
        if d == 7:
            assert used in finalused
            full += 1
            a = A.copy()
            for i,j in path:
                u,v = H[i]
                q,p = T[j]
                a[u] ^= (1 << v) | (1 << p)
                a[q] ^= (1 << p) | (1 << v)
            good += int(certify(a))
            return
        i = order[d]
        for b,new,ok,j in choices[i]:
            if (used & b or added & new) or (used | b) not in extend:
                continue
            nxt = allowed & ok
            if all(nxt & w for w in ws):
                path.append((i,j))
                dfs(d+1,used | b,added | new,nxt)
                path.pop()
    dfs(0,0,0,M)
print("common-matrix DFS nodes by depth",nodes,
      "legal pairings jointly witnessing all 11",full,"strong-3 among these",good)
```
