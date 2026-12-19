```python
from collections import Counter, deque
from functools import lru_cache
from math import isqrt
from random import Random
import sympy as sp

# Keep one marked thread long and parity-compress ALL the others.
# A certificate for this one thread then transfers to simultaneous,
# arbitrarily unequal stretches, since each compression lowers the
# margin or leaves it unchanged.
h = 12
E = ([(i, (i+1) % h) for i in range(h)] + [(h,i) for i in range(h)]
     + [(0,13),(3,14),(6,15),(13,14),(13,15),(14,15),(9,16),(14,17)])
n, q = 18, len(E)

def expand(lengths, skip=-1):
    adj = [[] for _ in range(n)]
    for j,((u,v),L) in enumerate(zip(E,lengths,strict=True)):
        if j == skip:
            continue
        for _ in range(L-1):
            w = len(adj)
            adj.append([u])
            adj[u].append(w)
            u = w
        adj[u].append(v)
        adj[v].append(u)
    return adj

def distances(adj,s):
    d = [-1]*len(adj)
    d[s] = 0
    todo = deque([s])
    while todo:
        u = todo.popleft()
        for v in adj[u]:
            if d[v] == -1:
                d[v] = d[u]+1
                todo.append(v)
    return d

def measure(adj):
    r = min(max(distances(adj,s)) for s in range(len(adj)))
    C = Counter(len(N)*len(adj[v]) for u,N in enumerate(adj) for v in N if u<v)
    return r,C

def certificate(j):
    u,v = E[j]
    B1,B3 = (expand([z]*q,j) for z in (1,3))
    u1,v1 = distances(B1,u),distances(B1,v)
    u3,v3 = distances(B3,u),distances(B3,v)
    if u1[v] >= 0:
        # In every compressed B, d >= d_min, and the better port has
        # eccentricity <= H. It is a center when floor((L+d)/2) >= H:
        # the long thread and a shortest port path form a retract cycle.
        H,d_min = min(max(u3),max(v3)),u1[v]
        return "cycle",max(2,2*H-d_min)
    # The two port heights lie in [max(u1),max(u3)] and [max(v1),max(v3)].
    # L >= their absolute difference puts a diametral midpoint on the thread.
    return "bridge",max(1,max(u3)-max(v1),max(v3)-max(u1))

S = 10**32
@lru_cache(None)
def unit(p):
    a = isqrt(S*S//p)
    return a,a+int(a*a*p != S*S)

def bounds(C):
    lo = hi = 0
    for p,m in C.items():
        a,b = unit(p)
        lo += min(m*a,m*b)
        hi += max(m*a,m*b)
    return lo,hi

def minimum(rows):
    a,b,C,tag = min(rows,key=lambda x:x[0])
    expr = sum(m/sp.sqrt(p) for p,m in C.items())
    for lo,hi,D,t in rows:
        if lo<=b:
            assert sp.simplify(sum(m/sp.sqrt(p) for p,m in D.items())-expr)==0
    return expr,tag

rng = Random(20261203)
stats = Counter()
certs = {}
rows = {"cycle":[],"bridge":[]}
for j,(u,v) in enumerate(E):
    kind,K = certificate(j)
    certs.setdefault((kind,K),[]).append(j)
    profiles = [[z]*q for z in (1,2,3)]
    profiles += [[rng.choice((1,1,1,2,3,4,5,8,11)) for _ in E] for _ in range(5)]
    for t,profile in enumerate(profiles):
        for L in sorted({max(2,K-1),max(2,K),max(2,K+1)}):
            full = profile.copy()
            full[j] = L
            red = [x if x<=3 else 2+x%2 for x in full]
            red[j] = L
            r,C = measure(expand(full))
            rr,Cr = measure(expand(red)) if red!=full else (r,C.copy())
            removed_pairs = (sum(full)-sum(red))//2
            diff = C.copy()
            diff.subtract(Cr)
            diff[4] -= 2*removed_pairs
            assert not any(diff.values()) and r-rr<=removed_pairs
            stats["direct pairs checked"] += 1
            if red!=full:
                stats["nontrivial simultaneous compressions"] += 1

            B = expand(red,j)
            du,dv = distances(B,u),distances(B,v)
            expected = ((L+du[v])//2 if kind=="cycle"
                        else (L+max(du)+max(dv)+1)//2)
            if L < K:
                stats[kind,"below cutoff, radius differs from formula"] += int(rr!=expected)
                continue
            assert rr==expected
            margin = C.copy()
            margin[4] -= 2*(r-1)
            lo,hi = bounds(margin)
            rows[kind].append((lo,hi,margin,(j,t,L,r,rr)))
            test = margin.copy()
            if kind=="cycle":
                test[4] -= 2                 # margin >= 1
            else:
                test[2] -= 2; test[4] += 1  # margin >= sqrt(2)-1/2
            assert bounds(test)[0]>=0
            stats[kind,"certified full profiles"] += 1

print("Skeleton: twelve-site wheel (rim edges 0..11, spokes 12..23), then",E[24:])
print("All marked-edge uniform cutoffs, grouped as (type,K): edge indices")
for key,indices in sorted(certs.items()):
    print(key,indices)
print("Any assignment with maximum length at least",max(K for _,K in certs),
      "is covered, regardless of every other length.")
print("Checks:",dict(stats))
for kind in rows:
    print(kind,"smallest directly tested above-cutoff margin and (edge,profile,L,r,r_compressed):",
          minimum(rows[kind]))
```
