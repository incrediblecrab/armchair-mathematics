```python
from itertools import combinations
from functools import reduce
from operator import and_
from collections import Counter, defaultdict
import numpy as np

# Score all masks, including those rightly discarded as counterexamples by
# the triple screen. This distinguishes a global maximum from a screen maximum.
rows = [4120,100,521,1044,98,67,42,14352,1601,1412,2316,12432,10369,802]
V = set(range(14))
E = [(u,v) for u,row in enumerate(rows) for v in sorted(V) if row>>v&1]
free = [(0,12),(2,0),(2,3),(3,2),(3,4),(5,0),(6,3),(8,6),(8,9),(8,10),
        (9,2),(9,7),(9,8),(9,10),(10,2),(10,3),(10,8),(10,11),(12,0),(13,8),(13,9)]
bit = {e:(1<<free.index(e) if e in free else 0) for e in E}
heavy = [e for e in E if rows[e[0]].bit_count()>3 and sum((row>>e[1])&1 for row in rows)>3]
protected = {(12,0),(8,6)}
groups = defaultdict(list)
for k in range(3):
    for d in combinations(range(28),k):
        groups[tuple(sorted({i%14 for i in d}))].append(frozenset(d))
assert sum(map(len,groups.values())) == 407

def balanced_masks(t,omit):
    # K is the intact set of base fibers. Verify D[K]-omit is strong.
    # Its lift is strong unless the signs there are a vertex coboundary.
    K = V-set(t)
    F = [(x,y) for x,y in E if x in K and y in K and (x,y)!=omit]
    for rev in (0,1):
        p = {min(K):0}
        for _ in K:
            for x,y in F:
                u,v = (y,x) if rev else (x,y)
                if u in p and v not in p:
                    p[v] = p[u]^bit[x,y]
        assert set(p)==K
    # Every remaining vertex over t attaches in both directions to K even
    # if both copies of omit are removed. Thus an unbalanced mask cannot fail.
    for u in t:
        assert any(x==u and y in K and (x,y)!=omit for x,y in E)
        assert any(y==u and x in K and (x,y)!=omit for x,y in E)
    piv = {}
    for x,y in F:
        z = p[x]^p[y]^bit[x,y]
        while z:
            i = z.bit_length()-1
            if i not in piv:
                piv[i] = z
                break
            z ^= piv[i]
    ids = np.array([0],dtype=np.uint32)
    for i in range(21):
        if i in piv:
            continue
        w = 1<<i
        for j in sorted(piv):
            if (w&piv[j]).bit_count()%2:
                w ^= 1<<j
        assert all((w&z).bit_count()%2==0 for z in piv.values())
        ids = np.concatenate((ids,ids^w))
    assert len(ids)==1<<(21-len(piv))
    return ids

def pack(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def unpack(m,n):
    buf = np.frombuffer(m.to_bytes((n+7)//8,"little"),dtype=np.uint8)
    return np.unpackbits(buf,bitorder="little",count=n).astype(bool)

def expand(ids,omit):
    allbits = (1<<len(ids))-1
    flip = {e:pack((ids&b)!=0) if b else 0 for e,b in bit.items()}
    f,g = [],[]
    for x,y in E:
        m = flip[x,y]
        for i in (0,1):
            if i==0 and (x,y)==omit:
                continue
            for j,gate in ((i,allbits^m),(1-i,m)):
                if gate==allbits:
                    f.append((x+14*i,y+14*j))
                elif gate:
                    g.append((x+14*i,y+14*j,gate))
    return (f,g),flip

def reach(graph,d,u,full):
    f = [(x,y) for x,y in graph[0] if x not in d and y not in d]
    g = [(x,y,m) for x,y,m in graph[1] if x not in d and y not in d]
    r = [0]*28
    r[u] = full
    while True:
        old = r.copy()
        for x,y in f:
            r[y] |= r[x]
        for x,y,m in g:
            r[y] |= r[x]&m
        if r==old:
            return r

N = 1<<21
nonstrong = np.zeros(N,dtype=bool)
score = np.full(N,len(protected),dtype=np.uint8)
for omit in [None]+[e for e in heavy if e not in protected]:
    bad = np.zeros(N,dtype=bool)
    balanced_pairs = 0
    for t,ds in groups.items():
        ids = balanced_masks(t,omit)
        balanced_pairs += len(ids)
        if omit is not None:
            ids = ids[~nonstrong[ids]]
        if not len(ids):
            continue
        full = (1<<len(ids))-1
        g,flip = expand(ids,omit)
        failed = 0
        if omit is None:
            rev = ([(y,x) for x,y in g[0]],[(y,x,m) for x,y,m in g[1]])
        for d in ds:
            if omit is None:
                keep = [v for v in range(28) if v not in d]
                a = reach(g,d,keep[0],full)
                b = reach(rev,d,keep[0],full)
                failed |= full ^ reduce(and_,(a[v]&b[v] for v in keep),full)
            else:
                x,y = omit
                if x in d:
                    continue
                m = flip[omit]
                keep = (full^m if y not in d else 0) | (m if y+14 not in d else 0)
                if keep & ~failed:
                    a = reach(g,d,x,full)
                    failed |= keep & ~((a[y] & (full^m)) | (a[y+14]&m))
        bad[ids[unpack(failed,len(ids))]] = True
    if omit is None:
        nonstrong = bad
    else:
        score += bad
    print("omitted orbit, balanced (mask,projection) pairs, distinct failures:",
          omit,balanced_pairs,int(np.count_nonzero(bad)),flush=True)

strong = ~nonstrong
best = int(np.max(score[strong]))
print("all masks",N,"strong",int(np.count_nonzero(strong)),
      "global critical-heavy-orbit histogram bins 0..10",
      np.bincount(score[strong],minlength=11).tolist())
print("global maximum",best,"first maximizing masks",np.flatnonzero(strong & (score==best))[:20].tolist())
```
