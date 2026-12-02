```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import gcd

p, k, target = 37, 6, 31
inv = [0] + [pow(x, -1, p) for x in range(1, p)]
bit = [1 << x for x in range(p)]
budgets = [
    (7,7,7,7), (7,7,7,8), (7,7,7,9), (7,7,8,8),
    (7,7,8,9), (7,8,8,8), (8,8,8,8), (8,9,9,10),
    (9,9,9,9), (6,7,7,7,9), (6,7,7,8,8), (7,7,7,7,8)
]

def axes():
    seen = set()
    for tail in combinations(range(2,p), k-2):
        A = (0,1) + tail
        if A not in seen:
            for a in A:
                for b in A:
                    if a != b:
                        c = inv[(b-a) % p]
                        seen.add(tuple(sorted((x-a)*c % p for x in A)))
            yield A

@cache
def unrestricted(n, f):
    if n == 0:
        return ((),)
    if f == 0:
        return ()
    return tuple((a,)+v for a in range((n+f-1)//f, n+1)
                 for v in unrestricted(n-a, f-1) if not v or v[0] <= a)

def local(A, limit):
    # Every nonempty section can put one site at (0,1) by a shear
    # and a height scaling fixing the entire axis pointwise.
    base = sum(bit[a] for a in A)
    aset = set(A)
    pool = []
    for y in range(1,p):
        for x in range(p):
            if (x,y) == (0,1):
                continue
            slopes = sum(bit[(a-x)*inv[y] % p] for a in A)
            if y != 1:
                slopes |= bit[x*inv[(1-y) % p] % p]
            if (base | slopes).bit_count() <= limit:
                pool.append((x,y,slopes))
    needed = {(1,): k}
    selected = [(0,1)]
    heights = Counter({1:1})

    def visit(start, B):
        for i in range(start,len(pool)):
            x,y,S = pool[i]
            C = B | S
            if C.bit_count() > limit or heights[y] == k:
                continue
            lines = {}
            for u,v in selected:
                if y == v:
                    continue
                b = (u-x)*inv[(y-v) % p] % p
                C |= bit[b]
                if C.bit_count() > limit:
                    break
                lines[b] = lines.get(b, 1 + ((x+b*y) % p in aset)) + 1
                if lines[b] > k:
                    break
            else:
                selected.append((x,y))
                heights[y] += 1
                U = tuple(sum(z >= s for z in heights.values())
                          for s in range(1,max(heights.values())+1))
                needed[U] = min(needed.get(U, p), C.bit_count())
                visit(i+1,C)
                heights[y] -= 1
                if not heights[y]:
                    del heights[y]
                selected.pop()
    visit(0,base)
    return needed

def caps(D):
    E,r = 36-sum(D),len(D)
    return tuple(min(36-k-d, E+(r-2)*min(k,d-k+1),
                     gcd(k-1,36) if d == k else 36) for d in D)

divs = [q for q in range(1,37) if 36 % q == 0]
K = [[min(q*((a+q-1)//q+(b+q-1)//q-1) for q in divs)
      for b in range(37)] for a in range(37)]

@cache
def raw(U,V):
    out = [0]*(len(U)+len(V)-1)
    for i,a in enumerate(U):
        for j,b in enumerate(V):
            out[i+j] = max(out[i+j], K[a][b])
    return tuple(out)

@cache
def possible(D, opts):
    r, E = len(D), 36-sum(D)
    order = sorted(range(r), key=lambda i:len(opts[i]))
    if any(not v for v in opts):
        return False
    mx = [max(map(sum,opts[i])) for i in order]
    mn = [min(map(sum,opts[i])) for i in order]
    internal = {(i,j):tuple(sum(d >= h for l,d in enumerate(D)
                                if l != i and l != j) for h in range(1,2*k))
                for i in range(r) for j in range(r) if i != j}
    def dfs(depth, left, chosen, layers):
        if depth == r:
            return left == 0
        i = order[depth]
        for U in opts[i]:
            n = sum(U)
            if not sum(mn[depth+1:]) <= left-n <= sum(mx[depth+1:]):
                continue
            L = list(layers)
            for j,V in chosen:
                if n+sum(V)-k > 36-D[i]-D[j]:
                    break
                for m,w in enumerate(raw(U,V)):
                    L[m] = max(L[m],w-internal[i,j][m])
            else:
                for m in range(2*k-3,-1,-1):
                    L[m] = max(L[m],L[m+1])
                if sum(L) <= E and dfs(depth+1,left-n,chosen+[(i,U)],L):
                    return True
        return False
    return dfs(0,target,[],[0]*(2*k-1))

@cache
def relaxed(d,c):
    return tuple(U for n in range(c,0,-1)
                 for U in unrestricted(n,min(k,d-k+1)))

def options(A,D,cut):
    return tuple(relaxed(d,c) if d > cut else
                 tuple(sorted((u for u,cost in data[A].items()
                               if cost <= d and sum(u) <= c),
                              key=lambda u:(-sum(u),u)))
                 for d,c in zip(D,caps(D)))

reps = list(axes())
data = {A:local(A,9) for A in reps}
print("k=6 axis orbits:",len(reps),flush=True)
for d in range(6,10):
    print("d",d,"distribution of exact maximum off-axis population:",
          sorted(Counter(max(sum(u) for u,cost in v.items() if cost<=d)
                         for v in data.values()).items()),flush=True)

for D in budgets:
    live = reps[:]
    for cut in sorted(set(D)):
        if cut > 9:
            for A in live:
                data[A] = local(A,cut)
        groups = {}
        for A in live:
            opts = options(A,D,cut)
            groups.setdefault(opts,[]).append(A)
        live = []
        best = 0
        cap_pass = 0
        for opts, members in groups.items():
            total = sum(max(map(sum,us),default=0) for us in opts)
            best = max(best,total)
            if total >= target:
                cap_pass += len(members)
                if possible(D,opts):
                    live.extend(members)
        print("D",D,"through d",cut,"max capped total",best,
              "axes passing total",cap_pass,"axes passing joint profiles+layers",len(live),
              flush=True)
        if not live:
            break
    if live:
        print("locally feasible orbit representatives:",live[:8],flush=True)
```
