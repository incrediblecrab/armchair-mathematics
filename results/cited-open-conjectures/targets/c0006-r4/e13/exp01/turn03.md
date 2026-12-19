```python
from itertools import combinations, combinations_with_replacement
from collections import defaultdict
from functools import lru_cache
from math import comb

# Stateless run. Compute a necessary local domain for each of the two
# saturated stars. Project onto TWO whole ranks, the anchor, and one
# blue neighbour x. Unspecified edges are red in this projection only:
# a blue AP found using mandatory edges survives every completion.
def has_ap6(seq, blue):
    n = len(seq)
    B = [[blue(seq[i], seq[j]) for j in range(n)] for i in range(n)]
    active = B
    for length in range(1, 5):
        nxt = [[False]*n for _ in range(n)]
        for v in range(n):
            seen = False
            if length % 2:
                for u in range(v):
                    nxt[u][v] = B[u][v] and seen
                    seen |= active[u][v]
            else:
                for w in range(n-1, v, -1):
                    nxt[v][w] = B[v][w] and seen
                    seen |= active[v][w]
        active = nxt
    return any(any(row) for row in active)

def direct(seq, blue):
    return any(blue(a,f) and blue(f,b) and blue(b,e) and blue(e,c) and blue(c,d)
               for a,b,c,d,e,f in combinations(seq,6))

# cut = number of selected ranked vertices after the anchor before the
# 38-to-1 wrap. gap = number before x in cyclic order after the anchor.
# pre = 1 if x is encountered before the wrap. early = 1 if the arc
# from the anchor to x has no common red neighbour, 0 for the other arc.
allowed = defaultdict(set)
accepted_words = defaultdict(set)
tests = checked = 0
for low in combinations(range(10),5):
    L = set(low)
    w = tuple(int(i not in L) for i in range(10))
    cnt = [(w[:i].count(0), w[:i].count(1)) for i in range(11)]
    if any(v > u for u,v in cnt):
        continue
    for cut in range(11):
        h,k = cnt[cut]
        for gap in range(11):
            p,q = cnt[gap]
            for pre in (0,1):
                if (pre and gap>cut) or (not pre and gap<cut):
                    continue
                cyc = [-2] + list(range(gap)) + [-1] + list(range(gap,10))
                c = 1+cut+pre
                seq = cyc[c:] + cyc[:c]
                for early in (0,1):
                    def blue(i,j):
                        if i==j: return False
                        i,j = min(i,j),max(i,j)
                        if i==-2: return j==-1
                        if i==-1: return (j<gap)==bool(early)
                        return w[i]>=w[j]
                    bad = has_ap6(seq,blue)
                    tests += 1
                    if tests % 37 == 1:
                        assert bad == direct(seq,blue)
                        checked += 1
                    if not bad:
                        allowed[h,k,pre,early].add((p,q))
                        accepted_words[h,k].add(w)

print("12-vertex ordered projections",tests,"direct tuple cross-checks",checked,
      "viable (cut,side,gap) signatures",sum(map(len,allowed.values())),flush=True)

# For six saturated ranks the prefix-count vector is a partition in a
# 6-by-5 rectangle. Equal ranks form blue cliques; a prefix with more
# high-rank than low-rank vertices gives a blue K6 using the remaining
# low-rank vertices. Keep the SAME cut vector for all seven outsiders.
part = [tuple(reversed(t)) for t in combinations_with_replacement(range(6),6)]
rpairs = list(combinations(range(6),2))
profiles = defaultdict(list)
for H in part:
    if any((H[r],H[s]) not in accepted_words for r,s in rpairs):
        continue
    dom = [[set(),set()] for _ in (0,1)]
    for P in part:
        for pre in (0,1):
            if any((p>h if pre else p<h) for p,h in zip(P,H)):
                continue
            for early in (0,1):
                if all((P[r],P[s]) in allowed[H[r],H[s],pre,early]
                       for r,s in rpairs):
                    dom[pre][early].add(sum(P))
    profiles[sum(H)].append((H,dom))

print("cut profiles by ranked vertices before wrap",
      [len(profiles[m]) for m in range(31)],flush=True)
for m in range(31):
    print("m",m,"gap unions (post/late, post/early, pre/late, pre/early)",
          [".".join(map(str,sorted(set().union(*(d[b][e] for _,d in profiles[m])))))
           for b,e in ((0,0),(0,1),(1,0),(1,1))],flush=True)

# Count the union of star masks exactly by a deterministic subset DP;
# do not enumerate C(37,7) masks per anchor. A DP state remembers every
# cut profile still compatible with the *same* incident edge colours.
# This counts a necessary-condition relaxation, not complete colourings.
N = 38
def star(a):  # zero based
    cut = N-1-a
    Hdom = [(m,d) for m in range(31) if 0 <= cut-m <= 7
            for H,d in profiles[m]]
    allH = (1<<len(Hdom))-1
    ok = {}
    cutok = [0]*8
    for i,(m,d) in enumerate(Hdom):
        cutok[cut-m] |= 1<<i
        for t in range(37):
            pre = int(t<cut)
            for j in range(7):
                if t-j in (d[pre][0] | d[pre][1]):
                    ok[t,j] = ok.get((t,j),0) | 1<<i

    # Return counts and union of possible blue positions, separated
    # according to the colour of the edge to the paired anchor.
    target = 0 if a%2==0 else 36
    @lru_cache(None)
    def visit(t,j,hs,ab):
        if t==cut: hs &= cutok[j]
        if not hs or j+37-t<7: return (0,0,0,0)
        if t==37:
            return (int(j==7 and ab==0),0,int(j==7 and ab==1),0)
        r,rm,b,bm = visit(t+1,j,hs,0 if t==target else ab)
        if j<7:
            u,um,v,vm = visit(t+1,j+1,hs & ok.get((t,j),0),
                              1 if t==target else ab)
            r += u
            b += v
            rm |= um | ((1<<t) if u else 0)
            bm |= vm | ((1<<t) if v else 0)
        return r,rm,b,bm
    out = visit(0,0,allH,0)
    visit.cache_clear()
    return out

S = [star(a) for a in range(N)]
print("s : joint star-mask counts by joining-edge colour (red,blue); "
      "independent star domains intersected on that edge only",flush=True)
for s in range(19):
    ar,arm,ab,abm = S[2*s]
    br,brm,bb,bbm = S[2*s+1]
    print(s+1,ar*br,ab*bb,"single-star counts",(ar,ab),(br,bb),
          "possible blue sites",((arm|abm).bit_count(),(brm|bbm).bit_count()),
          flush=True)
print("unpruned single-star count",comb(37,7),flush=True)
```
