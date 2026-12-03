```python
from itertools import combinations
from collections import Counter
from functools import lru_cache

N = 25
V = range(N)

# At v, scan its red neighbours clockwise starting just after v.
# A possible red edge between them must run from an earlier X to a
# later Y. At saturation there are seven of each. The maximal allowed
# red graph gives the fewest blue paths, so rejection here is exact
# for the projection, without fixing any optional edge in the search.
def local_ok(word, cut):
    m = len(word)
    order = list(range(cut, m)) + list(range(cut))
    row = [0] * m
    col = [0] * m
    best = 0
    for i, u in enumerate(order):
        for j in range(m-1, i, -1):
            v = order[j]
            a, b = sorted((u, v))
            if word[a] == 0 and word[b] == 1:
                continue
            # Odd-numbered edges extend an even column-ending prefix
            # in their row; even-numbered edges extend an odd prefix
            # in their column. Updates use strict earlier positions.
            odd = row[i] + 1
            even = col[j] + 1 if col[j] else 0
            if odd >= 7:
                return False
            row[i] = max(row[i], even)
            col[j] = max(col[j], odd)
    return True

def brute(word, cut):
    order = list(range(cut,14)) + list(range(cut))
    def blue(a,b):
        x,y = sorted((order[a],order[b]))
        return not (word[x] == 0 and word[y] == 1)
    return not any(all(blue(u,v) for u,v in zip(path,path[1:]))
                   for a,b,c,d,e,f,g,h in combinations(range(14),8)
                   for path in [(a,h,b,g,c,f,d,e)])

words = []
for xx in combinations(range(14),7):
    X = set(xx)
    w = tuple(int(i not in X) for i in range(14))
    # A prefix with more Y than X gives a blue 8-clique: take
    # every prefix Y and every suffix X.
    if any(2*sum(w[:i]) > i for i in range(1,15)):
        continue
    cuts = tuple(c for c in range(15) if local_ok(w,c))
    if cuts:
        words.append((w,cuts))
assert all(local_ok(w,c) == brute(w,c) for w,_ in words[::max(1,len(words)//8)]
           for c in (0,3,7,11,14))
print("saturated-star words",len(words),"word/cut pairs",sum(len(c) for _,c in words))
print("surviving words by number of neighbours after anchor",
      [sum(c in cuts for _,cuts in words) for c in range(15)])
print("word frequencies by allowable cut count",sorted(Counter(len(c) for _,c in words).items()))
print("examples", [(''.join("XY"[b] for b in w),c) for w,c in words[:8]])

# Project all viable star words onto two marked neighbours u,w, the
# next and preceding anchors of a clockwise red triangle v,u,w.
# Marks must be X,Y. Record how many other common red neighbours
# are possible on the two permitted arcs for each marked pair.
# Four physical gaps in the LINEAR order: before a, (a,b), (b,c),
# after c. The original boundary is kept, never identified by symmetry.
@lru_cache(None)
def options(role, g0,g1,g2,g3):
    gaps = (g0,g1,g2,g3)
    # Tokens are physical gaps (0..3), marks U/W, and order boundary |.
    tok = ((1,'U',2,'W',3,'|',0),
           (2,'U',3,'|',0,'W',1),
           (3,'|',0,'U',1,'W',2))[role]
    # The cache below builds profiles independent of available gap sizes.
    out = set()
    for gaplen,caps in profiles[role]:
        if all(x<=y for x,y in zip(gaplen,gaps)):
            out.add(caps)
    # Coordinatewise dominated caps never help this necessary condition.
    return tuple(p for p in out if not any(q!=p and all(x<=y for x,y in zip(p,q))
                                            for q in out))

# For pair v,u, the other common neighbours are later Y's in v's
# scan; for pair w,v they are earlier X's. The marked triangle
# vertices themselves never contribute to the 22-outsider counts.
profiles = []
for role, tok in enumerate(((1,'U',2,'W',3,'|',0),
                            (2,'U',3,'|',0,'W',1),
                            (3,'|',0,'U',1,'W',2))):
    uniq = set()
    for w,cuts in words:
        for i,j in combinations(range(14),2):
            if w[i]!=0 or w[j]!=1:
                continue
            for cut in cuts:
                idx = {'U': i,'W': j,'|':cut}
                lo=0
                lengths=[0]*4
                good=True
                for m,t in enumerate(tok):
                    if isinstance(t,int):
                        hi=idx[tok[m+1]] if m+1<len(tok) else 14
                        if hi<lo:
                            good=False
                            break
                        lengths[t]=hi-lo
                        lo=hi
                    elif t!='|':
                        lo+=1
                if good:
                    uniq.add((tuple(lengths),(sum(w[i+1:])-1,j-sum(w[:j])-1)))
    profiles.append(tuple(uniq))
print("distinct gap-length/pair-cap profiles per anchor",list(map(len,profiles)),flush=True)

# Precompute the small Pareto frontiers by upward closure on the gap
# capacities, rather than rescanning the local profile list per triangle.
from itertools import product
fronts=[]
def frontier(points):
    best=-1
    out=[]
    for a,b in sorted(points,reverse=True):
        if b>best:
            out.append((a,b))
            best=b
    return tuple(out)
for prof in profiles:
    D={}
    for gl,cap in prof:
        D.setdefault(gl,set()).add(cap)
    for total in range(12,23):
        for a in range(total+1):
            for b in range(total-a+1):
                for c in range(total-a-b+1):
                    g=(a,b,c,total-a-b-c)
                    f=set(D.get(g,()))
                    for t in range(4):
                        if g[t]:
                            h=list(g)
                            h[t]-=1
                            f.update(D.get(tuple(h),()))
                    if f:
                        D[g]=frontier(f)
    fronts.append(D)

counts=Counter()
maxdouble=Counter()
impossible=[]
for a,b,c in combinations(V,3):
    g=(a,b-a-1,c-b-1,24-c)
    arc=(g[1],g[2],g[0]+g[3])
    raw=tuple(min(6,22-h) for h in arc)
    if sum(raw)<14:
        counts["arc alone"]+=1
        continue
    f=[D.get(g,()) for D in fronts]
    if not all(f):
        counts["no local star"]+=1
        impossible.append((a+1,b+1,c+1))
        continue
    # At anchor i, profile[0] caps pair (i,i+1), profile[1]
    # caps pair (i-1,i). A pair must meet BOTH of its endpoint caps.
    best=max(sum(min(raw[i],p[i][0],p[(i+1)%3][1]) for i in range(3))
             for p in product(*f))
    maxdouble[best]+=1
    counts["pair caps too small" if best<14 else "not excluded"]+=1
    if best<14:
        impossible.append((a+1,b+1,c+1))
print("triangle projection census",dict(counts))
print("upper bound on number of double attachments",sorted(maxdouble.items()))
if len(impossible)<=75:
    print("extra exclusions (1-based)",impossible)
```
