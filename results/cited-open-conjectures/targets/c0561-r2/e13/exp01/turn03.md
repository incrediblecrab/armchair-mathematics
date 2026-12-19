```python
from itertools import product, permutations, combinations, combinations_with_replacement
from collections import Counter, defaultdict
from functools import reduce, lru_cache
from operator import and_
from math import comb, prod
import time
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

start = time.monotonic()
P = list(product(range(4), repeat=5))
X = np.array(P, dtype=np.int16)
N = len(P)
ALL = (1 << N) - 1
LIM = comb(15, 6)
W = np.array([3**sum(a in (1, 2) for a in x) for x in P], dtype=np.int32)
S, T = 2*N, 2*N+1

def pack(v):
    return int.from_bytes(np.packbits(v, bitorder="little").tobytes(), "little")
def unpack(m):
    return np.unpackbits(np.frombuffer(m.to_bytes(128, "little"), dtype=np.uint8),
                         bitorder="little").astype(bool)
def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u

row, col, cap = [], [], []
def edge(i,j,w):
    row.append(i); col.append(j); cap.append(w)
for i,x in enumerate(P):
    edge(S,i,1); edge(i+N,T,1); edge(i+N,i,32769)
    for k in range(5):
        if x[k] < 3:
            edge(i,i+N+4**(4-k),32769)
G = csr_matrix((np.array(cap,dtype=np.int32),(row,col)), shape=(T+1,T+1))
G.sort_indices()
lp = np.arange(G.indptr[S],G.indptr[S+1])
rp = G.indptr[N+1:2*N+1]-1
assert np.array_equal(G.indices[lp],np.arange(N)) and np.all(G.indices[rp]==T)
def width(m):
    w = W*unpack(m)
    G.data[lp] = w
    G.data[rp] = w
    flow = maximum_flow(G,S,T,method="dinic")
    val = int(w.sum())-int(flow.flow_value)
    if val <= LIM:
        return val,0
    res = G-flow.flow
    res.eliminate_zeros()
    a = np.zeros(T+1,dtype=bool)
    a[breadth_first_order(res,S,directed=True,return_predecessors=False)] = True
    f = (w>0) & a[:N] & ~a[N:2*N]
    assert int(W[f].sum())==val
    return val,pack(f)

I = {(k,a,b):pack((X[:,k]>=a)&(X[:,k]<=b)) for k in range(5)
     for a in range(4) for b in range(a,4)}
probes = []
for p in P:
    if sum(p)==7:
        tv = list(product(*(range(a+1) for a in p)))
        tv.sort(key=lambda t:min(sum(t),7-sum(t)))
        boxes = tuple(reduce(and_,(I[k,b,b+3-a] for k,(a,b) in enumerate(zip(p,t))))
                      for t in tv)
        probes.append((p,tv,boxes))
assert len(probes)==155 and width(ALL)[0]==6435
def certify(f):
    chosen = [P[i] for i in bits(f)]
    assert not any(x!=y and all(a<=b for a,b in zip(x,y)) for x in chosen for y in chosen)
    weight = sum(prod(comb(3,a) for a in x) for x in chosen)
    assert weight>LIM
    cert = []
    for p,tv,_ in probes:
        t = next(t for t in tv if not any(all(b<=a<=b+3-z for a,b,z in zip(x,t,p))
                                          for x in chosen))
        cert.append((p,t))
    print("COUNTEREXAMPLE consecutive triples n=15 d=6:",weight,chosen,cert,flush=True)
    raise SystemExit

B = list(product(range(2),repeat=5))
ci = [P.index(tuple(1+a for a in b)) for b in B]
center = sum(1<<j for j in ci)
pairtests = [tuple(sum(1<<h for h,b in enumerate(B) if (b[i],b[j])==u)
                   for u in product(range(2),repeat=2)) for i,j in combinations(range(5),2)]
conf = [pack(np.all(X<=X[j],axis=1)|np.all(X>=X[j],axis=1)) for j in ci]
inc = [sum(1<<k for k,h in enumerate(ci) if not ((c>>h)&1)) for c in conf]
good = set()
total = 0
def enum(c,left):
    global total
    total += 1
    if not any(all(c&z for z in test) for test in pairtests):
        good.add(c)
    while left:
        u = left & -left
        left ^= u
        enum(c|u,left & inc[u.bit_length()-1])
enum(0,(1<<32)-1)
assert total==7581

# x -> permuted x or its global complement. "back" indexes the inverse map.
group = []
for perm in permutations(range(5)):
    for flip in range(2):
        xx = X[:,perm]
        lookup = (3-xx if flip else xx) @ np.array([256,64,16,4,1])
        cg = tuple(1<<B.index(tuple(b[k]^flip for k in perm)) for b in B)
        local = perm[4]==4 and set(perm[:2]) in ({0,1},{2,3})
        group.append((cg,np.argsort(lookup),local))
def rotate(hh,g):
    return sum(g[h] for h in hh)
def force(c):
    return sum(1<<ci[h] for h in bits(c))

todo = set(good)
survive = {}
hist = Counter()
rephist = Counter()
while todo:
    c = min(todo)
    hh = list(bits(c))
    orb = {}
    for g,back,_ in group:
        orb.setdefault(rotate(hh,g),back)
    assert orb.keys() <= todo
    todo.difference_update(orb)
    fc = force(c)
    m = (ALL ^ center) | fc
    for h in hh:
        m &= ~(conf[h] & ~fc)
    raw = width(m)[0]
    # Any profile lying in EVERY trace box still missed by fc would,
    # together with fc, shatter this probe. It can be deleted immediately.
    for p,tv,boxes in probes:
        free = [z for z in boxes if not z & fc]
        if not free:
            m = 0
            break
        m &= ~reduce(and_,free)
    assert not m or (m & fc)==fc
    v = width(m)[0] if m else 0
    hist[raw>LIM,v>LIM] += len(orb)
    rephist[raw>LIM,v>LIM] += 1
    if v>LIM:
        ar = unpack(m)
        for cc,back in orb.items():
            survive[cc] = pack(ar[back])
print("Central antichains",total,"with no shattered binary pair",len(good),
      "width results (before/after forced-trace deletion, labeled/orbits):",
      [(k,hist[k],rephist[k]) for k in sorted(hist)],flush=True)
print("Surviving central sizes:",sorted(Counter(c.bit_count() for c in survive).items()),
      "elapsed",round(time.monotonic()-start,1),flush=True)

desc = [(a,b,e) for a in range(4) for b in range(a,4) for e in (0,3)]
def canon(r):
    return min(tuple(sorted(r)),tuple(sorted((3-b,3-a,3-e) for a,b,e in r)))
roots = sorted({canon(r) for r in combinations_with_replacement(desc,2)})
def rootmask(r):
    m = ALL
    for k,(a,b,e) in zip((0,2),r):
        m &= ~(I[k,a,a] & I[k+1,b,b] & ~I[4,e,e])
    return m
openids = [0,1,2,3,4,5,6,7,9,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,28,
           31,32,33,34,35,36,37,38,39,40,41,42,43,45,48,49,50,52,53,54,55,56,57,
           58,60,63,64,65,67,68,69,70,71,76,77,80,81,82,87,90,91,93,96]
assert len(roots)==110 and len(openids)==68
tasks = []
for rid in openids:
    r = rootmask(roots[rid])
    ar = unpack(r)
    stab = [g for g,back,local in group if local and np.array_equal(ar,ar[back])]
    eligible = {c for c in survive if not (force(c) & ~r)}
    while eligible:
        c = min(eligible)
        hh = list(bits(c))
        eligible.difference_update(rotate(hh,g) for g in stab)
        tasks.append((rid,c,r & survive[c]))
print("Central-conditioned original subroots:",len(tasks),flush=True)

@lru_cache(maxsize=32)
def opts(c):
    fc = force(c)
    return sorted((tuple(z for z in boxes if not fc&z) for _,_,boxes in probes),key=len)
inv = [0]+[1/(k*k) for k in range(1,N+1)]
def branch(f,c,m):
    best,score = None,float("inf")
    for boxes in opts(c):
        q = 0.0
        for z in boxes:
            h = z & f
            if not h:
                break
            q += inv[h.bit_count()]
            if q>=score:
                break
        else:
            best,score = boxes,q
    if best is None:
        certify(f)
    dels = sorted({m&z for z in best},key=int.bit_count)
    keep = []
    for d in dels:
        assert d
        if not any((d&a)==a for a in keep):
            keep.append(d)
    return [m^d for d in keep]

# Breadth across all subroots first. Record unknowns even for untouched roots.
tasks.sort(key=lambda item:(item[1],item[0]))
stats = Counter()
pending = defaultdict(list)
deadline = start+255
for rid,c,m in tasks:
    if time.monotonic()>=deadline:
        pending[rid].append((c,m))
        continue
    v,f = width(m)
    stats["subroot_widths"]+=1
    if v<=LIM:
        stats["subroot_prunes"]+=1
    else:
        assert (f&force(c))==force(c)
        pending[rid].extend((c,child) for child in branch(f,c,m))
print("After initial width pass:",dict(stats),"pending nodes:",sum(map(len,pending.values())),
      "elapsed",round(time.monotonic()-start,1),flush=True)
order = sorted(pending,key=lambda r:len(pending[r]))
while order and time.monotonic()<deadline:
    for rid in order:
        stack = pending[rid]
        for _ in range(128):
            if not stack or time.monotonic()>=deadline:
                break
            c,m = stack.pop()
            v,f = width(m)
            stats["descendant_widths"]+=1
            if v<=LIM:
                stats["descendant_prunes"]+=1
            else:
                assert (f&force(c))==force(c)
                stack.extend((c,k) for k in branch(f,c,m))
    order = [rid for rid in order if pending[rid]]
remaining = sorted(r for r in pending if pending[r])
print("Final",dict(stats),"unresolved original IDs:",remaining,
      "remaining nodes:",sum(map(len,pending.values())),flush=True)
if not remaining:
    print("Exact maximum for five triples is 5005; rank 6 attains it.")
else:
    print("Unresolved central sizes:",
          sorted(Counter(c.bit_count() for stack in pending.values() for c,m in stack).items()))
```
