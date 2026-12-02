```python
from itertools import combinations
from collections import Counter
from time import monotonic

p = 23
inv = [0] + [pow(x, -1, p) for x in range(1, p)]
bit = [1 << x for x in range(p)]
def mask(xs):
    return sum(bit[x] for x in xs)

def affine_reps(d):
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

axes = [A for k in (3,4,5) for A in affine_reps(k)]
am = {A:mask(A) for A in axes}
caps = {A:{} for A in axes}
pts = [(x,y) for y in range(1,p) for x in range(p)]
line = []
for x,y in pts:
    row = []
    for X,Y in pts:
        h = (x-X)*inv[(y-Y)%p] % p if y != Y else p
        t = (x-h*y)%p if h != p else y
        row.append(p*h+t)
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
            l = row[P[j]]
            h = l//p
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
            # Independently certify the lower bound against all pairs of points.
            T = [(a,0) for a in A] + [pts[P[i]] for i in range(n) if chosen >> i & 1]
            hits = Counter()
            for (x,y),(X,Y) in combinations(T,2):
                if y == Y:
                    key = (p,y)
                else:
                    h = (x-X)*pow((y-Y)%p,-1,p)%p
                    assert B & bit[h]
                    key = (h,(x-h*y)%p)
                hits[key] += 1
            assert max(hits.values()) <= k*(k-1)//2
            best = size
        if size + pool.bit_count() <= best:
            return
        order,colors = [],[]
        todo,c = pool,0
        while todo:
            c += 1
            avail = todo
            while avail:
                v = avail & -avail
                i = v.bit_length()-1
                todo ^= v
                avail &= ~(v | adj[i])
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

def budgets(r,lo,total):
    if not r:
        yield ()
        return
    for d in range(lo,total//r+1):
        for tail in budgets(r-1,d,total-d):
            yield (d,)+tail

# Count axis-specific allocations. For budgets not tabulated yet, do NOT
# extrapolate capacities: leave only the independent geometric bounds.
def screen(cut):
    out = {}
    survivors = []
    for k in (3,4,5):
        for r in range(2,22//k+1):
            counts = [0]*4
            maxpop = -1
            for E in range(23-r*k):
                for D in budgets(r,k,22-E):
                    U = [22-k-d for d in D]
                    W = [min(u, E+sum(D)-d-max(D[:i]+D[i+1:]),
                             (r-2+E)*min(k,d-k+1))
                         for i,(u,d) in enumerate(zip(U,D))]
                    for A in axes:
                        if len(A) != k:
                            continue
                        counts[0] += 1
                        if min(U)<1 or sum(U)<23-k:
                            continue
                        counts[1] += 1
                        if min(W)<1 or sum(W)<23-k:
                            continue
                        counts[2] += 1
                        V = [min(w,caps[A][d]) if d<=cut else w
                             for w,d in zip(W,D)]
                        maxpop = max(maxpop,sum(V))
                        if sum(V)>=23-k:
                            counts[3] += 1
                            survivors.append((A,E,D,tuple(V)))
            out[k,r] = (counts,maxpop)
    return out,survivors

start = monotonic()
for d in range(3,11):
    eligible = [A for A in axes if len(A)<=d]
    for A in eligible:
        caps[A][d] = caps[A].get(d-1,0)
    orbits = 0
    for S in affine_reps(d):
        orbits += 1
        B = mask(S)
        catalog = []
        # Axis-fixed shears and transverse scalings realize AGL(1,23) on B.
        for b in S:
            for c in S:
                if b != c:
                    y = inv[(b-c)%p]
                    x = b*y%p
                    catalog.append((mask((x-y*s)%p for s in S),(y-1)*p+x))
        for A in eligible:
            M = am[A]
            P = [q for good,q in catalog if good&M == M]
            caps[A][d] = improve(A,P,B,caps[A][d])
    print("d",d,"slope orbits",orbits,"capacity histograms",
          {k:dict(sorted(Counter(caps[A][d] for A in eligible if len(A)==k).items()))
           for k in (3,4,5) if k<=d},flush=True)
    stats,surv = screen(d)
    print("survival by k,r through budget",d,
          {kr:v[0][-1] for kr,v in stats.items() if v[0][-1]},flush=True)
    if not surv:
        break

print("final counts: all / outside-point / cross-plane / with capacities; "
      "max capacity sum among cross-plane survivors")
for kr,v in stats.items():
    print(kr,*v)
print("remaining",len(surv),"first 30",surv[:30])
print("per-axis capacity table: row entries are budgets k through",d)
for k in (3,4,5):
    groups = {}
    for A in axes:
        if len(A)==k:
            profile = tuple(caps[A][j] for j in range(k,d+1))
            groups.setdefault(profile,[]).append(A[2:])
    for profile,tails in sorted(groups.items()):
        print(k,profile,"axis tails after (0,1):",tails)
print("seconds",round(monotonic()-start,2))
```
