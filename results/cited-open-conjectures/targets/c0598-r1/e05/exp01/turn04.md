```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from functools import lru_cache

# Use the 16-vertex host from turn 3 as a guide to select an actual
# child at each fresh-reply branch. Do not restrict the mask universe
# used to decide whether an old reply is impossible in every extension.
Y = list(combinations(range(5), 2))
labels = ['b'] + [('x', i) for i in range(5)] + Y
V = tuple(range(16))
def edge(i,j):
    if i > j:
        return edge(j,i)
    if i == j:
        return False
    if i == 0:
        return j <= 5
    if i <= 5:
        return j >= 6 and i-1 not in Y[j-6]
    return set(Y[i-6]).isdisjoint(Y[j-6])

N = {i:{j for j in V if edge(i,j)} for i in V}
B = {i:N[i] | {i} for i in V}
pairs = tuple(combinations_with_replacement(V,2))
safe = {C:set(V)-B[C[0]]-B[C[1]] for C in pairs}
hist = Counter()
for (i,j),R in safe.items():
    for r in R:
        for D in {tuple(sorted((u,v))) for u in B[i] for v in B[j]}:
            hist[len(B[r] & safe[D])] += 1
assert hist and min(hist) > 0 and all(safe.values())
dom = (1,6+Y.index((1,2)),6+Y.index((3,4)))
assert set.union(*(B[d] for d in dom)) == set(V)
print("independent one-round fixed certificate: placements, safe states, "
      "legal (C,r,D) obligations, reply multiplicity histogram, dominating triple",
      len(pairs),sum(map(len,safe.values())),sum(hist.values()),sorted(hist.items()),dom)

paths = Counter()
root = Counter()
longest = ()
def extend(p):
    global longest
    if len(p)==1 or p[0]<p[-1]:
        paths[len(p)] += 1
        if 0 in (p[0],p[-1]):
            root[len(p)] += 1
        if len(p)>len(longest):
            longest=p
    for v in N[p[-1]]-set(p):
        if not any(v in N[u] for u in p[:-1]):
            extend(p+(v,))
for i in V:
    extend((i,))
print("unoriented induced paths by order",sorted(paths.items()),
      "with root as endpoint",sorted(root.items()),"longest witness",longest)

@lru_cache(None)
def truth(n):
    if n==0:
        return (),1
    cols,U = truth(n-1)
    shift=1<<(n-1)
    return tuple(c | (c<<shift) for c in cols)+(U<<shift,), U|(U<<shift)

def rooted_masks(Q):
    n=len(Q)
    cols,U=truth(n)
    valid=U
    for t in permutations(range(1,n),3):
        q=(0,)+t
        for slot in range(1,5):
            p=q[:slot]+(n,)+q[slot:]
            if any(edge(Q[a],Q[b]) != (j==i+1)
                   for i,a in enumerate(p) if a<n
                   for j,b in enumerate(p[i+1:],i+1) if b<n):
                continue
            invalid=U
            for i,a in enumerate(p):
                if a<n:
                    invalid &= cols[a] if abs(i-slot)==1 else U^cols[a]
            valid &= ~invalid
    return valid

def guided(e):
    Q = [0,1,13,6,3+e,14]
    required = [((0,1),3),((1,2),4),((0,2),5)]
    trace=[]
    while True:
        n=len(Q)
        H=[{j for j in range(n) if Q[j] in B[Q[i]]} for i in range(n)]
        cols,U=truth(n)
        valid=rooted_masks(Q)
        @lru_cache(None)
        def moves(C):
            return sorted({tuple(sorted((u,v))) for u in H[C[0]] for v in H[C[1]]})
        def old(r,D):
            return H[r]-H[D[0]]-H[D[1]]
        def fresh(r,D):
            return valid & cols[r] & ~(cols[D[0]]|cols[D[1]])
        @lru_cache(None)
        def immediate(C,r):
            return any(not old(r,E) and not fresh(r,E) for E in moves(C))
        best=None
        for C,r in required:
            for D in moves(C):
                if all(immediate(D,s) for s in old(r,D)):
                    F=fresh(r,D)
                    k=(F.bit_count(),r,D,C)
                    if best is None or k<best[0]:
                        best=(k,F)
        if best is None:
            S = {C:set(range(n))-H[C[0]]-H[C[1]]
                 for C in combinations_with_replacement(range(n),2)}
            sizes=[sum(map(len,S.values()))]
            while True:
                T={C:{r for r in R if all(H[r]&S[D] for D in moves(C))}
                   for C,R in S.items()}
                if T==S:
                    break
                S=T
                sizes.append(sum(map(len,S.values())))
            print("exit edge",e,"guided trace (r,D,mask choices,taken mask,host vertex)",
                  trace,"terminal host order",Q,"terminal fixed trajectory",sizes,
                  "all retained requirements win here",all(r in S[C] for C,r in required))
            break
        (nf,r,D,C),F=best
        options=[]
        for v in set(V)-set(Q):
            mask=sum(1<<j for j,w in enumerate(Q) if w in N[v])
            if (F>>mask)&1:
                options.append((mask,v))
        assert options, (e,Q,best[0])
        mask,v=min(options)
        trace.append((r,D,nf,mask,v))
        required.append((D,n))
        Q.append(v)
for e in (0,1):
    guided(e)
```
