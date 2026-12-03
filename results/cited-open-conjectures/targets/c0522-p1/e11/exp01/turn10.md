```python
from collections import Counter
from functools import cache
from itertools import combinations, product
import networkx as nx

def edge(i,j):
    return (min(i,j),max(i,j))

def pairings(v):
    if not v:
        yield ()
    else:
        for i in range(1,len(v)):
            for r in pairings(v[1:i]+v[i+1:]):
                yield (edge(v[0],v[i]),)+r

def count_pm(v, es):
    a = [0]*24
    for i,j in es:
        a[i] |= 1<<j
        a[j] |= 1<<i
    @cache
    def p(s):
        if not s:
            return 1
        b = s & -s
        t = s ^ b
        n = a[b.bit_length()-1] & t
        z = 0
        while n:
            j = n & -n
            z += p(t ^ j)
            n ^= j
        return z
    return p(sum(1<<i for i in v))

# Is the local counterexample H[O]=C4 (turn 2) an entire viable
# minimality branch? Try forcing ux, where u is any ordinary row and
# x is the exceptional row. All four ordinary rows have zero spare slots.
O = tuple(range(4))
u,x,y = 0,4,5
B = tuple(range(5,12))
outside = tuple(range(12,24))
ho = set(combinations(O,2))-{(0,1),(2,3)}
rootH = ho | {(i,j) for i in range(5) for j in B if (i,j)!=(x,y)}
fixedG = {(i,j) for i,j in combinations(range(24),2)
          if (i in O or j in O) and (i,j) not in rootH}
fixedG.add((x,y))
target = (u,x)

# First omit b in D=B. Take the largest possible x-slack (any three
# outsiders up to permutation). Test both path flips using only edges
# guaranteed by ordinary-row saturation.
endpool = (1,2,3)+outside
single = double = unblocked = 0
for ends in combinations(endpool,4):
    for paths in pairings(ends):
        def can(a,b):
            return edge(u,a) in fixedG and b not in outside[:3]
        if any(can(a,b) or can(b,a) for a,b in paths):
            single += 1
        elif any(can(a,b) and tuple(sorted(set(ends)-{a,b})) in fixedG
                 for a,b in product(ends,repeat=2) if a!=b):
            double += 1
        else:
            unblocked += 1
print("C4, ux, omitted B column: path partitions, single flip, double only, unresolved:",
      single+double+unblocked,single,double,unblocked,flush=True)
assert unblocked == 0

# Now include all B. Fix one root PM on B-y by symmetry. For each
# representative triple T of extras, enumerate EVERY possible matching
# M on B+T of a purported witness using ux. In the lower graph consisting
# only of the forced G-edges, M, and the root PM, count PMs avoiding ux.
# Omitting all x-outsider edges from the lower graph is safe.
P = {(6,7),(8,9),(10,11)}
hist = Counter()
for k in range(4):
    for ordinary in combinations((1,2,3),k):
        T = ordinary+outside[:3-k]
        S = (u,x)+B+T
        baseG = {e for e in fixedG|P if set(e)<=set(S)}-{target}
        for M in pairings(B+T):
            if any(e in rootH for e in M):
                continue
            n = count_pm(S,baseG|set(M))
            hist[n] += 1
print("C4, ux, all B: (T-type,compatible M) count, min/max guaranteed PMs avoiding ux, zeros:",
      sum(hist.values()),min(hist),max(hist),hist[0],flush=True)
assert min(hist)>0

# General joint necessary test for the non-K4 ordinary graphs. Enumerate
# exact ordinary slack profiles, including slack placed on other rows.
# The exceptional x is relaxed to one of the 13 exchangeable vertices
# outside O+B (it is accessible to B). At most one of the 13 can be
# B-blind: otherwise H contains K7,6. Such a cut has a 6-matching in
# its 13 vertices by the two induced degree bounds >=3, and is forbidden
# by the exposability argument of turn 9.
#
# Encode the nonordinary part of the slack profile as a sorted multiset
# of nonzero four-bit columns; zero columns fill out the 13. For each
# ordinary G-edge either it has a possible B-containing witness or its
# entire B-omitting slack pattern must be imposed in H. Iterate jointly
# because the latter can destroy a previously possible B-containing half.
@cache
def profiles(cap, lo=1):
    ans = [()]
    for m in range(lo,16):
        rem = tuple(v-((m>>i)&1) for i,v in enumerate(cap))
        if min(rem)>=0:
            ans.extend((m,)+s for s in profiles(rem,m))
    return ans

for h in nx.graph_atlas_g():
    if len(h)!=4 or not h.number_of_edges() or max(dict(h.degree()).values())>2:
        continue
    Hord = {edge(i,j) for i,j in h.edges()}
    Ged = set(combinations(O,2))-Hord
    if not any(set(M)<=Ged for M in pairings(O)):
        continue
    caps = tuple(2-h.degree(i) for i in O)
    cnt = Counter()
    bpatterns = Counter()
    for prof in profiles(caps):
        # Keep one representative for each choice of a blind vertex,
        # including a zero column and the possibility of no blind vertex.
        cols = prof+(0,)*(13-len(prof))
        HH = Hord | {(i,4+j) for j,m in enumerate(cols) for i in O if m>>i&1}
        L = [{j for j in range(17) if edge(i,j) in HH} for i in O]
        omit = {}
        for u,v in Ged:
            U,W = L[u],L[v]
            if len(U)!=2 or len(W)!=2:
                omit[u,v] = None
            elif U==W:
                omit[u,v] = {tuple(sorted(U))}
            elif U.isdisjoint(W):
                omit[u,v] = {edge(a,b) for a,b in product(U,W)}
            else:
                omit[u,v] = None
        for blindmask in [-1]+sorted(set(cols)):
            if blindmask>=0 and blindmask.bit_count()>2:
                continue
            z = -1 if blindmask<0 else 4+cols.index(blindmask)
            blindset = set(O)|{z}
            category = "none" if z<0 else ("blind hits row" if blindmask else "blind misses rows")
            cnt[category,"profiles"] += 1
            H = set(HH)
            while True:
                add = set()
                for u,v in Ged:
                    # Three generic accessible zero columns suffice to
                    # represent all unused labels in a possible triple.
                    pool = (set(O)|set(range(4,4+len(prof)))|
                            set(range(4+len(prof),min(17,8+len(prof))))|
                            ({z} if z>=0 else set()))-{u,v}
                    possible = False
                    for T in combinations(sorted(pool),3):
                        access = set(T)-blindset
                        if not access:
                            continue
                        # In a PM using uv there are 1 or 3 edges from
                        # T to B. In the former case the other two pair.
                        if len(access)<3 and not any(tuple(sorted(set(T)-{w})) not in H
                                                     for w in access):
                            continue
                        if any(edge(u,a) not in H and edge(v,b) not in H
                               for w in access for a,b in (tuple(set(T)-{w}),
                                                           tuple(reversed(tuple(set(T)-{w}))))):
                            continue
                        possible = True
                        break
                    if not possible:
                        if omit[u,v] is None:
                            break
                        add |= omit[u,v]
                else:
                    if any(i<4 and e not in HH for e in add for i in e):
                        break
                    if add<=H:
                        cnt[category,"pass"] += 1
                        if z>=0:
                            bpatterns[tuple(sorted(h.degree(i) for i in O if blindmask>>i&1))]+=1
                        break
                    H |= add
                    if any(sum(j in e for e in H)+7*(j==z)>9 for j in range(4,17)):
                        break
                    continue
                break
    print("H[ordinary] =", sorted(Hord), "profile counts:", sorted(cnt.items()),
          "passing blind attachments by ordinary H-degrees:", sorted(bpatterns.items()),flush=True)
```
