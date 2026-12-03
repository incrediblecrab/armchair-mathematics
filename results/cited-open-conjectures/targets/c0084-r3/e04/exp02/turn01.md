```python
from itertools import product, permutations, combinations
from collections import Counter

B = 6
P = [p for p in product(range(-B, B+1), repeat=3) if sum(p) % 2 == 0]
idx = {p:i for i,p in enumerate(P)}
G = [tuple(a*b for a,b in zip(perm,sign))
     for perm in permutations((1,2,3)) for sign in product((1,-1), repeat=3)]
gi = {v:i for i,v in enumerate(G)}
E = [(1,0,0),(0,1,0),(0,0,1)]
R = E + [tuple(E[i][h]+s*E[j][h] for h in range(3))
         for i,j in combinations(range(3),2) for s in (-1,1)]
C = [tuple((2 if a in E else 1)*x for x in a) for a in R]
dot = lambda a,b: sum(x*y for x,y in zip(a,b))
def dom(p): return tuple(sorted(map(abs,p), reverse=True))
def le(a,b): return a[0]<=b[0] and a[0]+a[1]<=b[0]+b[1] and sum(a)<=sum(b)
D = list(map(dom,P))
tops = sorted(set(D), key=lambda p:(dot((5,3,1),p),p))

# Signed columns encode v(e_j). Thus these are the inversions of v^{-1} on positive roots.
def invbit(v,a):
    t = [(1 if c>0 else -1)*a[abs(c)-1] for c in v]
    return int(next(x for x in t if x) < 0)
inv = [tuple(invbit(v,a) for a in R) for v in G]
def reflect_col(c,a,h):
    b = tuple((1 if c>0 else -1)*x for x in E[abs(c)-1])
    d = dot(a,b)
    u = tuple(x-d*y for x,y in zip(b,h))
    return next((i+1)*x for i,x in enumerate(u) if x)
sv = [[gi[tuple(reflect_col(c,a,h) for c in v)] for v in G] for a,h in zip(R,C)]

lengths, vmax, L = [], [], []
for p in P:
    b = [dot(a,p) for a in R]
    row = [sum(abs(n-i) for n,i in zip(b,I)) for I in inv]
    m = max(row)
    v = row.index(m)
    assert row.count(m)==1 and inv[v]==tuple(int(n<=0) for n in b)
    lengths.append(row); vmax.append(v); L.append(m)

# Each entry is (root number, coroot displacement, target weight ID,
# actual length change under the left reflection, literal maximality).
edges = []
for i,p in enumerate(P):
    row = []
    for j,h in enumerate(C):
        f = sv[j][vmax[i]]
        for sign in (-1,1):
            k = sign
            while (q := tuple(p[t]+k*h[t] for t in range(3))) in idx:
                n = idx[q]
                dl = lengths[n][f]-L[i]
                assert dl % 2 and (dl>0)==(L[n]>L[i])
                row.append((j,k,n,dl,f==vmax[n]))
                k += sign
    assert len({e[2] for e in row})==len(row)
    edges.append(row)

tot = Counter()
by_a = [Counter() for _ in range(B+1)]
det_hist, miss_gap = Counter(), Counter()
best = None
def counts(i,adj):
    c = Counter(e[0] for e in adj[i])
    return tuple(c[j] for j in range(9))
def describe(i,e,Q):
    j,k,n,dl,lit = e
    return dict(alpha=R[j], mirror_level=dot(R[j],P[i])+k,
                target=P[n], actual_finite_columns=G[sv[j][vmax[i]]],
                actual_length=L[i]+dl, maximal_length=L[n],
                literal=lit, defect=Q[n])

for lam in tops:
    W = 9+dot((5,3,1),lam)
    S = {i for i,d in enumerate(D) if le(d,lam)}
    adj = {i:[e for e in edges[i] if e[2] in S] for i in S}
    Q = {i:9+len(adj[i])-W for i in S}
    assert min(Q.values())>=0
    wi = idx[tuple(-x for x in lam)]
    assert L[wi]==W==max(L[i] for i in S) and Q[wi]==0
    orbit_q = {}
    for i in S:
        assert orbit_q.setdefault(D[i],Q[i])==Q[i]
        assert 9+sum(e[3]<0 for e in adj[i])==L[i]

    # Independent witness test: propagate positivity down covers of the
    # maximal-representative poset. Compare with spherical dominance.
    path_next = {}
    pos_shapes = [d for d,q in orbit_q.items() if q>0]
    for i in sorted(S,key=L.__getitem__,reverse=True):
        if Q[i]>0:
            path_next[i] = None
        else:
            for j,k,n,dl,lit in adj[i]:
                if lit and dl==1 and n in path_next:
                    path_next[i] = n
                    break
        assert (i in path_next)==any(le(D[i],d) for d in pos_shapes)

    if lam==(1,1,0):
        print("control:", W, "degree histogram", dict(Counter(W+q for q in Q.values())),
              "origin string counts", counts(idx[(0,0,0)],adj))

    st = Counter(tops=1,pairs=len(S))
    for i in sorted(S):
        if Q[i]: continue
        st["zero"] += 1
        st["zero_nonextremal"] += D[i]!=lam
        if i not in path_next: continue
        st["needs"] += 1
        up = [e for e in adj[i] if e[3]>0]
        hits = [e for e in up if Q[e[2]] and e[4]]
        misses = [e for e in up if Q[e[2]] and not e[4]]
        st["positive_literal_edges"] += len(hits)
        st["positive_missed_edges"] += len(misses)
        st["bottoms_with_miss"] += bool(misses)
        st["no_positive_image"] += not (hits or misses)
        st["failures"] += not hits
        st["direct_failures"] += bool(misses) and not hits
        det_hist[len(hits)] += 1
        for e in misses:
            miss_gap[L[e[2]]-L[i]-e[3]] += 1
        key = (bool(hits),not bool(misses),len(hits),W,lam,P[i])
        if best is None or key<best[0]:
            path = [i]
            while path_next[path[-1]] is not None:
                path.append(path_next[path[-1]])
            example = dict(lam=lam,top_weight=P[wi],top_finite=G[vmax[wi]],
                           top_length=W,bottom=P[i],bottom_finite=G[vmax[i]],
                           bottom_length=L[i],bottom_strings=counts(i,adj),
                           positive_cover_path=[(P[n],L[n],Q[n]) for n in path],
                           literal_up=[describe(i,e,Q) for e in up if e[4]])
            if misses:
                e = max(misses,key=lambda e:L[e[2]]-L[i]-e[3])
                example["missed_positive_image"] = describe(i,e,Q)
                example["missed_target_strings"] = counts(e[2],adj)
            best = key,example
    tot.update(st); by_a[lam[0]].update(st)

print("root order:",R)
print("totals:",dict(tot))
print("by a: (a,tops,pairs,zero,needs,bottoms_with_miss,failures)")
for a,s in enumerate(by_a):
    print((a,*(s[k] for k in ("tops","pairs","zero","needs","bottoms_with_miss","failures"))))
print("literal positive detectors per bottom needing detection:",sorted(det_hist.items()))
print("missed positive edge counts by target max length minus actual length:",sorted(miss_gap.items()))
if best:
    print("example:",best[1])
```
