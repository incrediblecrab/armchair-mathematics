```python
from itertools import product
from functools import lru_cache

# Compress long runs of degree-three rim vertices in the same disk family.
# A rim fan word has corners h,u_0,...,u_L, triangles h u_i u_{i+1};
# bit i says whether that triangle is centered. Only h,u_0,u_L have
# outside neighbors. Fix h's color to 3 by permuting the four colors.
# A row is (color(u_0),color(u_L),seen(u_0),seen(u_L),seen(h)).
# Mask 15 means "already sees at least three", not necessarily all four.
def cap(m):
    return 15 if m.bit_count() >= 3 else m

def dominates(p,q):
    return all((a | b) == a for a,b in zip(p,q))

def maximal(rows):
    groups = {}
    for a,b,*s in rows:
        groups.setdefault((a,b),set()).add(tuple(s))
    out = []
    for (a,b),ss in sorted(groups.items()):
        best = []
        for s in sorted(ss,key=lambda s:-sum(x.bit_count() for x in s)):
            if not any(dominates(t,s) for t in best):
                best.append(s)
                out.append((a,b,*s))
    return frozenset(out)

def edge(t):
    rows = []
    for a,b in product(range(4),repeat=2):
        if not t:
            rows.append((a,b,8 | (1<<b),8 | (1<<a),(1<<a) | (1<<b)))
        elif len({a,b,3}) == 3:
            # Giving the center the fourth color saturates all three corners.
            rows.append((a,b,15,15,15))
    return maximal(rows)

@lru_cache(None)
def append(T,t):
    E = edge(t)
    return maximal((a,b,A,B,cap(H|I)) for a,x,A,X,H in T
                   for y,b,Y,B,I in E if x==y and cap(X|Y)==15)

@lru_cache(None)
def table(w):
    return edge(int(w)) if len(w)==1 else append(table(w[:-1]),int(w[-1]))

@lru_cache(None)
def covers(T,S):
    return all(any(p[:2]==q[:2] and dominates(p[2:],q[2:]) for p in T) for q in S)

# Independently enumerate the actual graph, allowing ALL four choices at
# each center (not just the fourth); compare maximal saturated rows.
def direct(w):
    L = len(w)
    hub = L+1
    N = [set() for _ in range(L+2+w.count("1"))]
    def link(a,b):
        N[a].add(b)
        N[b].add(a)
    for i in range(L+1): link(hub,i)
    j = L+2
    for i,t in enumerate(w):
        link(i,i+1)
        if t=="1":
            for u in (i,i+1,hub): link(j,u)
            j += 1
    terminals = (0,L,hub)
    internal = [v for v in range(len(N)) if v not in terminals]
    rows = set()
    for c in product(range(4),repeat=len(N)-1):
        col = c[:hub]+(3,)+c[hub:]
        def seen(v):
            return cap(sum(1<<d for d in {col[u] for u in N[v]}))
        if all(seen(v)==15 for v in internal):
            rows.add((col[0],col[L],*(seen(v) for v in terminals)))
    return maximal(rows)

for l in (1,2,3,4):
    for w in map("".join,product("01",repeat=l)):
        assert direct(w)==table(w),w
print("Direct maximal-row checks passed on all 30 words of lengths 1..4.")

# Start at length two to retain at least one internal rim vertex when
# shortening, and never introduce an edge between the two fan endpoints.
basis = ["00","01","10","11"]
i = 0
while i<len(basis):
    w = basis[i]
    for b in "01":
        v = w+b
        if not any(covers(table(v),table(q)) for q in basis):
            basis.append(v)
    i += 1
print("Initial closed list:",[(q,len(table(q))) for q in basis])
# Remove redundant basis elements while preserving cover and shorter reps.
for q in sorted(basis,key=lambda q:(-len(q),q)):
    if any(p!=q and len(p)<=len(q) and covers(table(q),table(p)) for p in basis):
        basis.remove(q)
def representative(w):
    matches = [q for q in basis if covers(table(w),table(q))]
    assert matches,w
    return min(matches,key=lambda q:(len(q),q))
print("Representatives:",[(q,len(table(q))) for q in basis])
print("Length-two seeds:",[(q,representative(q)) for q in ("00","01","10","11")])
print("Closure: representative, representative after 0, representative after 1")
for q in basis: print(q,representative(q+"0"),representative(q+"1"))
print("Maximum representative length",max(map(len,basis)))
```
