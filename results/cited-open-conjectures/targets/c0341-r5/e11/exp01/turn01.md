```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, deque
from math import gcd
import json

# Enumerate all basic feasible boundary laws by integer minors, including
# degenerate bases. Work in units of 1/7 before normalizing each law.
rim = tuple(range(6))
masks = [m for m in range(64) if not (m & (((m << 1) & 63) | (m >> 5)))]
assert len(masks) == 18
cols = [(1,) + tuple((m >> i) & 1 for i in rim) for m in masks]
cols.append((7, 3, 3, 3, 3, 3, 3))

@lru_cache(None)
def minor(J):
    if not J:
        return 1
    r = len(J) - 1
    return sum((-1 if (r+i) % 2 else 1) * cols[j][r] * minor(J[:i]+J[i+1:])
               for i,j in enumerate(J) if cols[j][r])

laws = set()
bases = 0
for J in combinations(range(18), 7):
    d = minor(J)
    if not d:
        continue
    bases += 1
    nums = [(-1 if (6-i) % 2 else 1) * minor(J[:i]+J[i+1:]+(18,))
            * (1 if d > 0 else -1) for i in range(7)]
    if min(nums) < 0:
        continue
    w = [0]*18
    g = gcd(*nums)
    for j,n in zip(J,nums):
        w[j] = n//g
    D = sum(w)
    assert all(7*sum(n for n,m in zip(w,masks) if (m>>v)&1) == 3*D for v in rim)
    laws.add(tuple(w))
laws = sorted(laws)
print("independent rim masks", masks, "nonsingular bases", bases,
      "extreme laws", len(laws), "denominators", sorted(Counter(map(sum,laws)).items()), flush=True)

# Recursively split a face by an open ear in its interior. With f final
# 9-faces and perimeter n the remaining ears have total length (9*f-n)/2.
def possible(n,f):
    return n >= 3 and (9*f-n)%2 == 0 and (
        n == 9 if f == 1 else 9*f-n >= 2*(f-1))

def patches(C,f,nextv,root=False):
    n = len(C)
    if f == 1:
        if n == 9:
            yield (C,),nextv
        return
    budget = (9*f-n)//2
    for p in range(1,f//2+1):
        q = f-p
        for a in range(1 if root else n):
            R = C[a:]+C[:a]
            for t in range(1,n):
                lengths = (9-t,) if p == 1 else range(1,budget-(f-2)+1)
                for L in lengths:
                    if L < 1 or not possible(t+L,p) or not possible(n-t+L,q):
                        continue
                    X = tuple(range(nextv,nextv+L-1))
                    C1 = R[:t+1]+X
                    C2 = R[t:]+R[:1]+X[::-1]
                    for F,b in patches(C1,p,nextv+L-1):
                        for H,c in patches(C2,q,b):
                            yield F+H,c

transforms = [tuple((a+s*i)%6 for i in rim) for a in rim for s in (1,-1)]
def canonical(F):
    # A rim-rooted oriented face traversal labels every vertex; minimize
    # jointly over starting corners and reflection, not over boundary laws.
    K = []
    for sign in (1,-1):
        S = F if sign == 1 else tuple(C[::-1] for C in F)
        dart = {(u,C[(j+1)%9]):(i,j) for i,C in enumerate(S) for j,u in enumerate(C)}
        for a in rim:
            R = tuple((a+sign*i)%6 for i in rim)
            lab = {v:i for i,v in enumerate(R)}
            Q = deque(zip(R,R[1:]+R[:1]))
            seen = set()
            desc = []
            while Q:
                e = Q.popleft()
                if e not in dart:
                    continue
                i,j = dart[e]
                if i in seen:
                    continue
                seen.add(i)
                C = S[i][j:]+S[i][:j]
                desc.append(tuple(lab.setdefault(v,len(lab)) for v in C))
                Q.extend((v,u) for u,v in zip(C,C[1:]+C[:1]))
            assert len(desc)==4 and len(lab)==18
            K.append(tuple(desc))
    return min(K)

disks = set()
hist = Counter()
for F,n in patches(rim,4,6,True):
    assert n == 18
    hist["histories"] += 1
    adj = [set() for _ in range(n)]
    rimshares = []
    for C in F:
        t = 0
        for u,v in zip(C,C[1:]+C[:1]):
            adj[u].add(v)
            adj[v].add(u)
            t += u<6 and v<6 and (u-v)%6 in (1,5)
        rimshares.append(t)
    if sum(map(len,adj)) != 42:
        continue
    hist["simple"] += 1
    # An odd cycle encloses one or three faces. A three-face cut has
    # length 6+9-2*t, with t the omitted face's number of rim edges.
    if max(rimshares)>3:
        continue
    hist["odd_girth_9"] += 1
    stops = set(rim) | {u for u in range(6,n) if len(adj[u]) != 2}
    long = False
    for u in stops:
        for v in adj[u]:
            prev,cur,L = u,v,1
            while cur not in stops:
                nxt, = adj[cur]-{prev}
                prev,cur,L = cur,nxt,L+1
            if L >= 6:
                long = True
                break
        if long:
            break
    if long:
        continue
    hist["ear_reduced"] += 1
    disks.add(canonical(F))
disks = sorted(disks)
print("ear histories (one initial endpoint fixed)", dict(hist),
      "rim-marked disk orbits", len(disks), flush=True)

def act(w,R):
    z = [0]*18
    for m,n in zip(masks,w):
        dest = sum(1<<R[i] for i in rim if (m>>i)&1)
        z[masks.index(dest)] = n
    return tuple(z)
law_orbits = {min(act(w,R) for R in transforms) for w in laws}
print("law orbits under full rim group", len(law_orbits),
      "aligned pairs before any joint symmetry reduction", len(disks)*len(laws))
with open("sixrim_four9_exact_data.json","w") as f:
    json.dump(dict(masks=masks,laws=laws,disks=disks),f,separators=(",",":"))
print("first disk (consistently oriented inner faces)", disks[:1])
```
