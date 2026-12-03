```python
from itertools import combinations
from collections import Counter
import numpy as np

A = [57344,10304,20520,36880,45064,18692,9218,35584,
     1664,1472,833,4258,28,67,39,25]
V = 65535

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def mask(xs):
    return sum(1 << x for x in xs)

def transpose(a):
    return [mask(u for u in range(16) if a[u] >> v & 1) for v in range(16)]

P = mask(u for u in range(16) if A[u].bit_count() > 3)
Q = V ^ P
assert Q == mask(v for v,b in enumerate(transpose(A)) if b.bit_count() > 3)
H = [(u,v) for u in bits(P) for v in bits(A[u] & Q)]
T = [(q,p) for q in bits(Q) for p in bits(A[q] & P)]
internal = [a & (P if P >> u & 1 else Q) for u,a in enumerate(A)]

Llist, Rlist = [], []
nb = [0]*65536
for L in range(1,V):
    b = L & -L
    nb[L] = nb[L ^ b] | internal[b.bit_length()-1]
    boundary = nb[L] & ~L
    rest = V ^ (L | boundary)
    for t in range(3-boundary.bit_count()):
        for extra in combinations(bits(rest),t):
            R = rest ^ mask(extra)
            if R:
                Llist.append(L)
                Rlist.append(R)
assert len(Llist) == 3810
ll,rr = (np.array(x,dtype=np.uint32) for x in (Llist,Rlist))
M = (1 << len(ll))-1
def pack(x):
    return int.from_bytes(np.packbits(x.astype(np.uint8),bitorder="little").tobytes(),"little")

def cross(u,v):
    return pack((ll >> u) & (rr >> v) & 1)

hc = [cross(u,v) for u,v in H]
tc = [cross(q,p) for q,p in T]
high = mask(i for i,(l,r) in enumerate(zip(Llist,Rlist))
            if (not l & Q and l.bit_count() >= 3) or
               (not r & P and r.bit_count() >= 3))
assert high.bit_count() == 723
rev = {}
for js in combinations(range(10),3):
    if len({T[j][0] for j in js}) == len({T[j][1] for j in js}) == 3:
        rev[1023 ^ mask(js)] = M ^ (tc[js[0]] | tc[js[1]] | tc[js[2]])
extend = [any((s & f) == s for f in rev) for s in range(1024)]
choices = []
for u,v in H:
    row = []
    for j,(q,p) in enumerate(T):
        if u != p and q != v and not (A[u] >> p & 1 or A[q] >> v & 1):
            new = (1 << (16*u+p)) | (1 << (16*q+v))
            row.append((1 << j,new,M ^ (cross(u,p) | cross(q,v)),j))
    choices.append(row)

pms = [mask(ix) for ix in combinations(range(18),8)
       if len({H[i][0] for i in ix}) == len({H[i][1] for i in ix}) == 8]
def forest(keep):
    labels = [1 << i for i in range(16)]
    for i in keep:
        u,v = H[i]
        if labels[u] == labels[v]:
            return False
        cc = labels[u] | labels[v]
        for x in bits(cc):
            labels[x] = cc
    return True

incident = [mask(i for i,e in enumerate(H) if u in e) for u in range(16)]
local = {0:M}
def local_ok(sub):
    if sub not in local:
        order = sorted(bits(sub),key=lambda i:len(choices[i]))
        def go(d,used,added,ok):
            if d == len(order):
                return ok
            out = 0
            for b,n,f,j in choices[order[d]]:
                if not (b & used or n & added) and extend[used | b]:
                    out |= go(d+1,used | b,added | n,ok & f)
            return out
        local[sub] = go(0,0,0,M)
    return local[sub]

# Independent exclusion screen: allow mixed cuts and impose the three
# retained reverse arcs on the same cut universe as the local repairs.
supports = mixed_full = mixed_with_reverse = 0
jobs = []
for ds in combinations(range(18),7):
    dm = mask(ds)
    keep = list(bits(((1 << 18)-1) ^ dm))
    if any(not (m & dm) for m in pms) or not forest(keep):
        continue
    supports += 1
    zero,one = M,0
    for i in keep:
        f = hc[i]
        one = (one & ~f) | (zero & f)
        zero &= ~f
    loc = M
    for inc in incident:
        loc &= local_ok(inc & dm)
    W = [one & hc[i] & loc for i in keep]
    if all(W):
        mixed_full += 1
        mixed_with_reverse += sum(all(w & r for w in W) for r in rev.values())
    hw = tuple(z for w in W if (z := w & high))
    if hw:
        jobs.append((len(hw),tuple(sorted(ds,key=lambda i:len(choices[i]))),
                     hw,zero,tuple(W)))
print("All 3810 cuts, including mixed: eligible heavy supports",supports,
      "allowing 11 separate sole-crossing witnesses after local repairs",mixed_full,
      "such (heavy support,retained reverse triple) pairs",mixed_with_reverse,flush=True)
print("Seven-switch strong-graph upper bounds, positive part:",
      sorted(Counter(job[0] for job in jobs).items()),flush=True)

# Find the exact optimum, counting all maximizing pairings. Strong graphs
# have an all-high-side witness for each critical heavy arc at seven switches.
# At completed pairings measure connectivity and score again using ALL cuts.
bestpath = None
for target in range(max(j[0] for j in jobs),0,-1):
    leaves = winners = 0
    for cap,order,hw,zero,W in jobs:
        if cap < target:
            continue
        path = []
        def dfs(d,used,added,allowed):
            global leaves,winners,bestpath
            if d == 7:
                leaves += 1
                valid = allowed & rev[used]
                if not (valid & zero):
                    exact = sum(bool(w & valid) for w in W)
                    assert exact == target
                    winners += 1
                    if bestpath is None:
                        bestpath = tuple(path)
                return
            i = order[d]
            for b,new,ok,j in choices[i]:
                if (b & used or new & added) or not extend[used | b]:
                    continue
                nxt = allowed & ok
                if sum(bool(w & nxt) for w in hw) >= target:
                    path.append((i,j))
                    dfs(d+1,used | b,added | new,nxt)
                    path.pop()
        dfs(0,0,0,M)
    print("target",target,"joint-coverage legal pairings",leaves,
          "strong-3 pairings",winners,flush=True)
    if winners:
        break

if bestpath is not None:
    a = A.copy()
    for i,j in bestpath:
        u,v = H[i]
        q,p = T[j]
        a[u] ^= (1 << v) | (1 << p)
        a[q] ^= (1 << p) | (1 << v)
    back = transpose(a)
    Ss = [mask(s) for t in range(3) for s in combinations(range(16),t)]
    def reach(rows,u,live):
        seen = todo = 1 << u
        while todo:
            b = todo & -todo
            todo ^= b
            add = rows[b.bit_length()-1] & live & ~seen
            todo |= add
            seen |= add
        return seen
    def strong(rows,back,S):
        live = V ^ S
        u = (live & -live).bit_length()-1
        return reach(rows,u,live) == reach(back,u,live) == live
    assert len(Ss) == 137 and all(strong(a,back,s) for s in Ss)
    critical,dispensable,heavycert = [],[],[]
    for u in range(16):
        for v in bits(a[u]):
            a[u] ^= 1 << v
            back[v] ^= 1 << u
            failed = [s for s in Ss if not strong(a,back,s)]
            if failed:
                S = failed[0]
                L = reach(a,u,V ^ S)
                R = V ^ (L | S)
                assert v in bits(R) and all(not (a[x] & R) for x in bits(L))
                critical.append((u,v))
                if (P >> u) & (Q >> v) & 1:
                    heavycert.append((u,v,L,S,R))
            else:
                dispensable.append((u,v))
            a[u] ^= 1 << v
            back[v] ^= 1 << u
    assert len(heavycert) == target and len(critical)+len(dispensable) == 56
    print("best seven-switch outgoing masks",a,"switches (forward,reverse)",
          [(H[i],T[j]) for i,j in bestpath],
          "(out,in)",dict(Counter((a[u].bit_count(),back[u].bit_count()) for u in range(16))),
          "passed 137/137; directly tested 56 x 137 arc/vertex deletions;",
          "critical",len(critical),"/56; dispensable",dispensable,
          "critical heavy (tail,head,L,S,R)",heavycert,flush=True)
```
