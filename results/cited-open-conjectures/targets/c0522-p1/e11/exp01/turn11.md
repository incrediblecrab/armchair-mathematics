```python
from collections import Counter
from functools import cache
from itertools import combinations, product
import networkx as nx

def edge(i,j):
    return min(i,j), max(i,j)

def mask(xs):
    return sum(1 << i for i in xs)

def adjacency(n, es):
    a = [0]*n
    for i,j in es:
        a[i] |= 1 << j
        a[j] |= 1 << i
    return a

def matching_counter(a):
    @cache
    def p(s):
        if not s:
            return 1
        b = s & -s
        t = s ^ b
        n = a[b.bit_length()-1] & t
        ans = 0
        while n:
            j = n & -n
            ans += p(t ^ j)
            n ^= j
        return ans
    return p

def pairings(v):
    if not v:
        yield ()
    else:
        for i in range(1,len(v)):
            for r in pairings(v[1:i]+v[i+1:]):
                yield (edge(v[0],v[i]),)+r

# Re-root the non-K4 survivors from turn 10. W consists of the original
# four ordinary rows and the one B-blind outsider. Any w with p(W-w)>0
# can instead be the outsider: the root still has its matching comprising
# xy, a PM of B-y, and a PM of W-w. Extendability guarantees its complement
# matches, and the same xy still has minimum H-codegree.
for name, hs in [
    ("P3+isolate; blind sees both leaves", [(0,1),(1,2),(0,4),(2,4)]),
    ("P4; blind sees one leaf", [(0,1),(1,2),(2,3),(3,4)]),
    ("P4; blind sees both leaves", [(0,1),(1,2),(2,3),(3,4),(0,4)])
]:
    H = set(hs)
    p = matching_counter(adjacency(5,set(combinations(range(5),2))-H))
    reroot = []
    for w in range(5):
        d = tuple(sorted(sum(i in e for e in H if w not in e)
                         for i in range(5) if i!=w))
        reroot.append((w,p(31 ^ (1<<w)),d))
    print(name, "reroot (w,exact PM count,ordinary H-degrees):", reroot)
    if name.startswith("P3"):
        assert any(n and d==(2,2,2,2) for _,n,d in reroot)
    elif name.endswith("one leaf"):
        assert any(n and d==(1,1,1,1) for _,n,d in reroot)

# C4 (possibly with another blind row outside it) and the remaining C5:
# every cycle vertex is saturated by seven B neighbors and two cycle
# neighbors. Show that ux is dispensable in either case if D=B.
V = set(range(24))
E = set(combinations(range(24),2))
B = tuple(range(5,12))
x,y,u = 4,5,0
xy = (x,y)
ux = (u,x)
P = {(6,7),(8,9),(10,11)}
for W in [(0,1,2,3),(0,1,2,3,12)]:
    A = set(W)
    outside = sorted(V-A-set(B)-{x})
    cycle = {edge(w,W[(i+1)%len(W)]) for i,w in enumerate(W)}
    H = cycle | {edge(w,b) for w,b in product(W,B)} | {edge(x,b) for b in B if b!=y}
    fixed = {e for e in E-H if set(e)&A} | {xy}
    # If b in D is omitted, the two augmenting paths have four distinct
    # endpoints outside B,u,x. Up to permutation x may miss any subset
    # of the first three outsiders. Use the worst case, all three missing.
    extra = sorted(V-set(B)-{u,x})
    paths = Counter()
    for ends in combinations(extra,4):
        for part in pairings(ends):
            def assign(i,j):
                return edge(u,i) in fixed and j not in outside[:3]
            if any(assign(i,j) or assign(j,i) for i,j in part):
                paths["one flip"] += 1
            elif any(assign(i,j) and tuple(sorted(set(ends)-{i,j})) in fixed
                     for i,j in product(ends,repeat=2) if i!=j):
                paths["two flips only"] += 1
            else:
                paths["unresolved"] += 1
    assert paths["unresolved"]==0 and sum(paths.values())==4095

    # Otherwise S=B+u+x+T. Fix the root three-matching P by relabeling
    # B-y. For EVERY compatible PM M of B+T, count PMs of S avoiding
    # ux using only fixed G-edges, P and M. Additional G-edges only help.
    hist = Counter()
    for k in range(4):
        for ordinary in combinations(sorted(A-{u}),k):
            T = ordinary+tuple(outside[:3-k])
            S = {u,x,*B,*T}
            base = {e for e in fixed|P if set(e)<=S}-{ux}
            for M in pairings(B+T):
                if H.intersection(M):
                    continue
                p = matching_counter(adjacency(24,base|set(M)))
                hist[p(mask(S))] += 1
                p.cache_clear()
    print("C%d, ux, B omitted:"%len(W),dict(paths),
          "B contained: guaranteed avoidance count -> tests:",sorted(hist.items()),
          flush=True)
    assert hist and min(hist)>0

# Check how far the D=B reduction extends BEYOND the previously tested
# c<=2 case, still only at a minimum-codegree 5+7 root.
tab = Counter()
small = {}
for h in nx.graph_atlas_g():
    if len(h)!=7:
        continue
    a = adjacency(7,nx.complement(h).edges())
    p = matching_counter(a)
    pm = tuple(p(127 ^ (1<<b)) for b in range(7))
    D = sum(n>0 for n in pm)
    roots = {y for y in h if pm[y] and h.degree(y)<=5
             and all(h.degree(b)<=4 for b in h if b!=y)}
    if not roots:
        continue
    orb = {y:{y} for y in roots}
    for pi in nx.algorithms.isomorphism.GraphMatcher(h,h).isomorphisms_iter():
        for y in roots:
            orb[y].add(pi[y])
    for y in roots:
        if y!=min(orb[y]):
            continue
        r = [4+(i==y)-h.degree(i) for i in range(7)]
        upper = [(8 if i==y else 11)+sum(r[j] for j in h[i])+8*r[i] for i in h]
        for c in (3,4):
            if h.degree(y)>c:
                continue
            legal = all(c*(12-r[i])<=upper[i] for i in h)
            tab[c,D,legal] += 1
            if legal and D<7:
                small.setdefault((c,D), (sorted(h.edges()),y,pm,r,upper))
print("Higher minimum codegrees: (c, |D|, passes two-walk bound) -> rooted types:",
      sorted(tab.items()))
for k,v in sorted(small.items()):
    print("surviving nonfull D representative",k,v)
```
