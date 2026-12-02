```python
from itertools import combinations
from collections import Counter
from pathlib import Path
from time import monotonic
import json

p = 23
inv = [0] + [pow(x, -1, p) for x in range(1, p)]
bit = [1 << x for x in range(p)]
def mask(xs):
    return sum(bit[x] for x in xs)

def slope_reps(d):
    seen = set()
    for tail in combinations(range(2, p), d-2):
        S = (0, 1) + tail
        if mask(S) in seen:
            continue
        yield S
        for a in S:
            for b in S:
                if a != b:
                    u = inv[(b-a) % p]
                    seen.add(mask((u*(x-a)) % p for x in S))

rows = json.loads(Path("p23_axcap_8.json").read_text())
caps = {tuple(A): dict(enumerate(v, len(A))) for A,v in rows}
axes = list(caps)
am = {A:mask(A) for A in axes}
points = [(x,y) for y in range(1,p) for x in range(p)]
line = []
for x,y in points:
    row = []
    for X,Y in points:
        h = (x-X)*inv[(y-Y)%p] % p if y != Y else p
        t = (x-h*y)%p if h != p else y
        row.append((h, p*h+t))
    line.append(row)

def improve(A,P,B,best):
    n,k = len(P),len(A)
    if n <= best:
        return best
    adj = [0]*n
    lines = {}
    for i,pt in enumerate(P):
        vi = 1 << i
        row = line[pt]
        for j in range(i):
            h,l = row[P[j]]
            if h != p and not (B & bit[h]):
                continue
            vj = 1 << j
            adj[i] |= vj
            adj[j] |= vi
            lines[l] = lines.get(l,0) | vi | vj
    incident = [[] for _ in P]
    for l,lm in lines.items():
        limit = k - int(l < p*p and l%p in A)
        if lm.bit_count() > limit:
            m = lm
            while m:
                v = m & -m
                incident[v.bit_length()-1].append((lm,limit))
                m ^= v
    def visit(pool,chosen,size):
        nonlocal best
        if size > best:
            best = size
        if size + pool.bit_count() <= best:
            return
        order,colors = [],[]
        todo,c = pool,0
        while todo:
            c += 1
            color = todo
            while color:
                v = color & -color
                i = v.bit_length()-1
                todo ^= v
                color &= ~(v | adj[i])
                order.append((v,i))
                colors.append(c)
        for z in range(len(order)-1,-1,-1):
            if size + colors[z] <= best:
                return
            v,i = order[z]
            pool ^= v
            take,rest = chosen | v, pool & adj[i]
            for lm,limit in incident[i]:
                if (take & lm).bit_count() >= limit:
                    rest &= ~lm
            visit(rest,take,size+1)
    visit((1 << n)-1,0,0)
    return best

start = monotonic()
for d in (9,10):
    for A in axes:
        caps[A][d] = caps[A][d-1]
    norbit = 0
    for S in slope_reps(d):
        B = mask(S)
        norbit += 1
        catalog = []
        for b in S:
            for c in S:
                if b != c:
                    y = inv[(b-c)%p]
                    x = b*y%p
                    catalog.append((mask((x-y*s)%p for s in S),(y-1)*p+x))
        for A in axes:
            M = am[A]
            P = [q for good,q in catalog if good&M == M]
            caps[A][d] = improve(A,P,B,caps[A][d])
    print("d",d,"B orbits",norbit,"capacity:axis count",
          {k:dict(sorted(Counter(caps[A][d] for A in axes if len(A)==k).items()))
           for k in (3,4,5)}, "elapsed",round(monotonic()-start,1),flush=True)

Path("p23_axcap_10.json").write_text(json.dumps(
    [[list(A),[caps[A][d] for d in range(len(A),11)]] for A in axes]))

def budgets(r,lo,total):
    if not r:
        yield ()
        return
    for d in range(lo,total//r+1):
        for tail in budgets(r-1,d,total-d):
            yield (d,)+tail

# Each allocation is (axis orbit, r, E, sorted d), with d counting
# ALL determined directions in each occupied vector plane except the axis.
surv = []
for k in (3,4,5):
    for r in range(2,22//k+1):
        counts = [0]*4
        maxpop = [-1]*3
        for A in axes:
            if len(A)!=k:
                continue
            for E in range(23-r*k):
                for D in budgets(r,k,22-E):
                    counts[0] += 1
                    # An outside point sees k+n_i distinct directions outside plane i.
                    U = [22-k-d for d in D]
                    maxpop[0] = max(maxpop[0],sum(U))
                    if min(U)<1 or sum(U)<23-k:
                        continue
                    counts[1] += 1
                    V = [min(u,caps[A].get(d,u)) for u,d in zip(U,D)]
                    maxpop[1] = max(maxpop[1],sum(V))
                    if sum(V)<23-k:
                        continue
                    counts[2] += 1
                    # From plane j towards off-axis points in i, no direction
                    # is in i or j. There are also <=r-2+E possible fiber heights.
                    W = [min(v,E+sum(D)-d-max(D[:i]+D[i+1:]),
                             (r-2+E)*min(k,d-k+1))
                         for i,(v,d) in enumerate(zip(V,D))]
                    maxpop[2] = max(maxpop[2],sum(W))
                    if min(W)<1 or sum(W)<23-k:
                        continue
                    counts[3] += 1
                    surv.append((A,E,D,W))
        print("k,r",k,r,"budget / one-point / capacity / cross",counts,
              "max summed bounds at each reached stage",maxpop)
print("survivors",len(surv),"first 20",surv[:20])
Path("p23_alloc10.json").write_text(json.dumps(surv))
```
