```python
from itertools import combinations, product, combinations_with_replacement
from collections import Counter

# Local obstruction to the restricted game. Write S for one shore, B for
# the other. Suppose a in S sees just its private x outside D, and has a
# nonneighbor t in S. Keep t as the S guard; write O0 = (G-D)-N[t].
# For EVERY b in B, x is universal in its component of O0-N[b]:
# a shortest obstruction starts x-y-z and induces t-b-a-x-y-z.
#
# Put the roamer at x. The robber is confined to a component Z of O0-N[x],
# even while the B guard changes. If b hits Z, switch to b. In each residual
# component W of Z-N[b], some r of Z adjacent to b touches W. Every such r
# is complete to W: otherwise x-a-b-r-s-u is induced. Now t,b fixed, the
# roamer can leave x and walk to r: W has NO edge back into N[x] in O0-N[b]
# by the first obstruction. If Z misses all B, it is likewise sealed with
# ANY b held fixed. Any same-side c nonadjacent to a hitting Z dominates Z,
# since otherwise x-a-b-c-r-s is induced. The only hard Z therefore has no
# B incidence, and all its colors belong to the same-side neighbors of a.
# Such a Z must have >=4 vertices and >=2 colors (otherwise one roamer
# suffices). In particular an a with no same-side edges wins unconditionally.
#
# Verify the three six-mark obstructions by exhaustive Boolean completion,
# without presuming the biclique is induced. '-' is forced absent.
def audit(order, edges, absent):
    E={tuple(sorted(e)) for e in edges.split()}
    F={tuple(sorted(e)) for e in absent.split()}
    universe=set(combinations(sorted(order),2))
    assert E.isdisjoint(F) and E|F<=universe
    free=sorted(universe-E-F)
    outcomes=Counter()
    for flags in product((0,1),repeat=len(free)):
        H=E|{e for e,f in zip(free,flags) if f}
        path=all((tuple(sorted((order[i],order[j]))) in H)==(j==i+1)
                 for i,j in combinations(range(6),2))
        outcomes[path]+=1
    assert not outcomes[False]
    return dict(outcomes)

print("local P6 certificates",
      audit("tbaxyz","tb ba ax xy yz","ta tx ty tz bx by bz ay az xz"),
      audit("xabrsu","xa ab br rs su","xb xr xs xu ar as au bs bu ru"),
      audit("xabcrs","xa ab bc cr rs","xb xc xr xs ac ar as br bs cs"))

# This directly excludes whole rooted partial graphs. No outside edges or
# other same-side edges have been fixed. A singleton shore needs no private
# representative, but every vertex of a nonsingleton shore does.
def shapes(cap):
    for p in range(1,cap+1):
        for q in range(p,cap+1):
            d=p+q
            if d<5 or d+(p if p>1 else 0)+(q if q>1 else 0)>24: continue
            if p>1 and q+1>cap or q>1 and p+1>cap: continue
            # At least 24-d anchor incidences.
            if p*(cap-q)+q*(cap-p)<24-d: continue
            yield p,q

for cap in (7,8,9):
    tight=[(p,q) for p,q in shapes(cap)
           if (p>=2 and q+1==cap) or (q>=2 and p+1==cap)]
    print("degree cap",cap,"all incidences excluded by a tight shore:",tight)

# For singleton-incidence profiles, the existence of even one suitable a
# suffices. Overestimate the mass in its same-side neighborhood by allowing
# it to pick the largest available color classes, regardless of their spare
# degrees. Tighten this by EXACTLY solving the one-shore degree/mass problem:
# does there exist an internal graph avoiding every local obstruction?
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
def shore_possible(m,opp,cap):
    n=len(m)
    if n==1: return True
    pairs=list(combinations(range(n),2))
    V={e:i+1 for i,e in enumerate(pairs)}
    def edge(a,b): return V[min(a,b),max(a,b)]
    C=[]; top=len(V)
    for a in range(n):
        others=[i for i in range(n) if i!=a]
        room=cap-opp-m[a]
        if room<0: return False
        if room<len(others):
            enc=CardEnc.atmost([edge(a,i) for i in others],bound=room,
                              top_id=top,encoding=EncType.seqcounter)
            top=enc.nv; C.extend(enc.clauses)
        if m[a]!=1: continue
        for mask in range(1<<len(others)):
            near=[i for j,i in enumerate(others) if mask>>j&1]
            if len(near)>room or len(near)==len(others): continue
            if len(near)>=2 and sum(m[i] for i in near)>=4: continue
            C.append([-edge(a,i) if i in near else edge(a,i) for i in others])
    with Solver(name='g4',bootstrap_with=C) as sol:
        return sol.solve()

def profiles(p,q,cap):
    for a in combinations_with_replacement(range(int(p>1),cap-q+1),p):
        for b in combinations_with_replacement(range(int(q>1),cap-p+1),q):
            if sum(a)+sum(b)==24-p-q and (p!=q or a<=b): yield a,b

from functools import lru_cache
shore_possible=lru_cache(None)(shore_possible)
for cap in (7,8,9):
    counts=Counter()
    d10=Counter()
    for p,q in shapes(cap):
        for a,b in profiles(p,q,cap):
            if not (shore_possible(a,q,cap) and shore_possible(b,p,cap)):
                result='restricted win'
            elif p==1 and a==(0,) and 1 in b:
                # Different conclusion: not a minimum-order candidate.
                # With the center h parked, O=G-N[h]. For a private x of a
                # singleton color c, no induced P4 in O can start at x
                # (prefix h-c). In x's component park a second cop at x:
                # each component outside N[x] has a neighbor of x complete
                # to it, since a partial neighbor makes such a P4. Thus
                # this component cannot resist two roamers.
                result='parked minimum-order filter only'
            else: result='not decided by local test'
            counts[result]+=1
            if p+q==10: d10[p,result]+=1
    print("cap",cap,"singleton incidence, d>=5",dict(counts))
    print("cap",cap,"d=10 by smaller shore",dict(sorted(d10.items())))

pending=[
(1,(0,1,1,1,1,1,1,1,2,5)),(1,(0,1,1,1,1,1,1,2,2,4)),
(1,(0,1,1,1,1,1,1,2,3,3)),(2,(1,1,1,1,1,1,2,2,2,2)),
(4,(1,1,1,1,1,1,2,2,2,2)),(1,(0,1,1,1,1,1,2,2,2,3)),
(1,(0,1,1,1,1,2,2,2,2,2))]
for p,m in pending:
    a,b=m[:p],m[p:]
    win=not(shore_possible(a,len(b),9) and shore_possible(b,p,9))
    parked=p==1 and a==(0,) and 1 in b
    print("previous budget case",p,m,"cross-pair win",win,"parked exclusion",parked)
    assert win or parked
```
