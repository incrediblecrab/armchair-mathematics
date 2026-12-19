```python
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb, prod
from time import monotonic
import numpy as np

# Same final-good hypothesis. Remove any ambiguity about "contested":
# retain >=2 unanimous chores and >=2 other columns, even if those columns
# are liked by only one agent or by all three. Turns 2-4 already settled
# the part with >=2 columns liked by exactly two agents.
start = monotonic()
original = {7: 303912, 8: 3436398, 9: 35641296}

def run(m):
    N, L = 1 << m, 3**m
    full, U = N-1, (1 << L)-1
    ps, hs = np.arange(N)[:,None], np.arange(N)[None,:]
    adverse_weight = np.zeros((N,N), np.int16)
    favorable_weight = adverse_weight.copy()
    loss = np.full_like(adverse_weight, -100)
    for j in range(m):
        own = (hs >> j) & 1
        adverse = ((ps >> j) & 1) != own
        adverse_weight += (1+own)*adverse
        favorable_weight += (1+own)*(~adverse)
        loss = np.maximum(loss, 3*(adverse_weight-3)-favorable_weight)
    loss2 = np.maximum(loss, 3*(adverse_weight-2)-favorable_weight)
    fair, tight = loss <= 0, loss2 <= 0
    strength = fair.astype(np.uint8) + tight.astype(np.uint8)

    ids = np.arange(L, dtype=np.int32)
    H = [sum(((((ids//3**j)%3)==i).astype(np.int32) << j) for j in range(m))
         for i in range(3)]
    def packed(x):
        return int.from_bytes(np.packbits(x, bitorder='little').tobytes(),'little')
    F = [[packed(row[h]) for row in fair] for h in H]
    T = [[packed(row[h]) for row in tight] for h in H]
    def weight(x):
        return (1,3,6)[len(set(x))-1]

    left = []
    canonical = labeled = 0
    for a in range(N):
        for b in range(a,N):
            if (full^(a|b)).bit_count() < 2:
                continue
            both, one = a&b, a^b
            pair = T[0][a] & T[1][b]
            either = (F[0][a]&T[1][b]) | (T[0][a]&F[1][b])
            for c in range(b,N):
                if ((both&~c)|(one&c)).bit_count() >= 2:
                    continue
                chores = (full^(a|b|c)).bit_count()
                if not 2 <= chores <= m-2:
                    continue
                canonical += 1
                labeled += 1 if a==c else 3 if a==b or b==c else 6
                if not ((pair&F[2][c]) or (either&T[2][c])):
                    left.append((a,b,c))
    expanded = sum(comb(m,j)*7**(m-j) for j in range(2,m-1))
    assert labeled + original[m] == expanded
    print("m",m,"additional canonical/labeled",canonical,labeled,
          "uniform-sign residual",len(left),"elapsed",round(monotonic()-start,1),flush=True)
    del F,T

    mags = np.arange(1,4,dtype=np.int8)[:,None]
    @lru_cache(800)
    def prefix(j,p,h):
        if not j:
            return np.array([0],np.int8),np.array([0],np.int8),np.array([True])
        pos, own = p>>(j-1), h>>(j-1)
        low = (1 << (j-1))-1
        d,r,f = prefix(j-1,p&low,h&low)
        v = mags if pos else -mags
        d = d + (1-3*own)*v
        r = np.maximum(r, (1-2*own)*v)
        return d.ravel(),r.ravel(),(f & (d<=3*r)).ravel()

    @lru_cache(12000)
    def exact(p,h):
        if tight[p,h]:
            return U,U
        d,r,f = prefix(m,p,h)
        return U if fair[p,h] else packed(f), packed(f & (d<=2*r))

    byowner = np.argsort(H[0],kind='stable')
    starts = np.searchsorted(H[0][byowner],np.arange(N))
    V1,V2 = (strength[:,h[byowner]] for h in H[1:])
    @lru_cache(12000)
    def partners(b,c):
        s = np.maximum.reduceat(V1[b]+V2[c],starts)
        return np.flatnonzero(s==4), np.flatnonzero(s==3)
    def oneflex(p,b,c):
        hs,ts = partners(b,c)
        cand = np.concatenate((hs,ts))
        order = np.argsort(np.concatenate((loss[p,hs],loss2[p,ts])),kind='stable')
        covered = 0
        for k in order:
            covered |= exact(p,int(cand[k]))[int(k>=len(hs))]
            if covered==U:
                return True
        return False

    rem = []
    for j,(a,b,c) in enumerate(left):
        if monotonic()-start > 260:
            rem.extend(left[j:])
            break
        if not any(oneflex(*v) for v in dict.fromkeys(((a,b,c),(b,a,c),(c,a,b)))):
            rem.append((a,b,c))
    print("m",m,"after flexible-row certificates",len(rem),"elapsed",
          round(monotonic()-start,1),flush=True)
    partners.cache_clear()
    del V1,V2

    I = [np.concatenate([h+(0 if i==relaxed else N) for relaxed in range(3)])
         for i,h in enumerate(H)]
    @lru_cache(28)
    def predicates(p):
        pairs = [exact(p,h) for h in range(N)]
        return tuple(v[0] for v in pairs)+tuple(v[1] for v in pairs)
    @lru_cache(250)
    def intersections(p,domain):
        return np.fromiter(((s&domain).bit_count() for s in predicates(p)),
                           count=2*N,dtype=np.int64)

    def verify(rows):
        P = tuple(predicates(p) for p in rows)
        nodes = 0
        def visit(box):
            nonlocal nodes
            nodes += 1
            if nodes > 160 or monotonic()-start > 275:
                return False
            sizes = [s.bit_count() for s in box]
            c = [intersections(p,s) for p,s in zip(rows,box)]
            volumes = c[0][I[0]]*c[1][I[1]]*c[2][I[2]]
            k = int(volumes.argmax())
            v = int(volumes[k])
            if v==prod(sizes):
                return True
            if not v:
                return False
            inside = [box[i] & P[i][I[i][k]] for i in range(3)]
            cur = list(box)
            children = []
            for i in sorted(range(3),key=lambda i: -(inside[i].bit_count()*65536//sizes[i])):
                out = cur[i]^inside[i]
                if out:
                    child = cur.copy()
                    child[i] = out
                    children.append(tuple(child))
                cur[i] = inside[i]
            assert v+sum(prod(s.bit_count() for s in child) for child in children)==prod(sizes)
            return all(visit(child) for child in children)
        return visit((U,U,U)),nodes

    undone = []
    used = Counter()
    for j,rows in enumerate(rem):
        if monotonic()-start > 274:
            undone.extend(rem[j:])
            break
        ok,nodes = verify(rows)
        if ok:
            used[nodes] += 1
        else:
            undone.append(rows)
    unresolved = sum(map(weight,undone))
    print("m",m,"rectangle certificates",sum(used.values()),"max nodes",max(used,default=0),
          "remaining canonical/labeled",len(undone),unresolved,
          "expanded sign matrices certified/total",expanded-unresolved,expanded,
          "original exact utility-matrix count",original[m]*3**(3*m),
          "expanded exact utility-matrix count certified",(expanded-unresolved)*3**(3*m),
          "first unresolved",undone[:6],"elapsed",round(monotonic()-start,1),flush=True)
    for f in (prefix,exact,predicates,intersections):
        f.cache_clear()

for m in (7,8,9):
    run(m)
```
