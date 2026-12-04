```python
from itertools import combinations
from functools import cmp_to_key
from time import monotonic
from pysat.solvers import Solver

core = (0, 1, 3, 4, 6)
def blue(a, b):
    return (a-b) % 8 in (0, 1, 2, 6, 7)

# Project an arbitrary t-word onto its first h and last s-h copies
# of each core letter. Its other m=t-s copies must lie in that
# letter's guard gap. Search unrestricted projected orders by SAT,
# blocking only paths certified for EVERY lift with m >= 1.
def projected(s, h, seconds):
    start = monotonic()
    q = 2*s+1
    types = [a for a in range(8) for _ in range(s if a in core else 1)]
    n = len(types)
    ids = [[i for i in range(n) if types[i] == a] for a in range(8)]
    Csets = [tuple((a+d)%8 for d in range(3)) for a in range(8)]
    Csets = [C for C in Csets if len(set(core).intersection(C)) == 2]
    models = 0
    counts = [0, 0, 0]
    with Solver(name='cadical195') as sat:
        lt = [[0]*n for _ in types]
        nv = 0
        for i,j in combinations(range(n), 2):
            nv += 1
            lt[i][j], lt[j][i] = nv,-nv
            if types[i] == types[j]:
                sat.add_clause([nv])
        for i,j,k in combinations(range(n),3):
            sat.add_clause([-lt[i][j],-lt[j][k],lt[i][k]])
            sat.add_clause([lt[i][j],lt[j][k],-lt[i][k]])
        sat.add_clause([lt[ids[5][0]][ids[7][0]]])
        while monotonic()-start < seconds:
            sat.conf_budget(3000)
            res = sat.solve_limited()
            if res is None:
                continue
            if not res:
                print("ALL LIFTS EXCLUDED",s,h,"t >=",s+1,"models",models,
                      "blocks balance/clique/two-gap",counts,flush=True)
                return True
            models += 1
            model = set(sat.get_model())
            order = sorted(range(n),key=cmp_to_key(
                lambda x,y: 0 if x == y else -1 if lt[x][y] in model else 1))
            w = [types[x] for x in order]
            ix = [[i for i in range(n) if w[i]==a] for a in range(8)]
            gap = {a:(ix[a][h-1],ix[a][h]) for a in core}
            seen = set()
            def block(k, comparisons):
                lits = set()
                for a,b in comparisons:
                    assert -1 <= a <= b <= n
                    if a < 0 or b == n or a == b or w[a] == w[b]:
                        continue
                    u = lt[order[a]][order[b]]
                    assert u in model
                    lits.add(-u)
                key = frozenset(lits)
                if key not in seen:
                    seen.add(key)
                    sat.add_clause(list(key))
                    counts[k] += 1
            def chain(p):
                v = sorted(p)
                return list(zip(v,v[1:]))

            # On the two core classes plus these two singletons there
            # is only one red edge. It must join AP-neighbour ranks.
            # Equivalently, L-R is 0 or 1, where L,R count core copies
            # outside the interval delimited by the two singletons.
            for a,b,x,y in [(0,1,2,7),(3,4,2,5)]:
                u,v = sorted([ix[x][0],ix[y][0]])
                rel = [(u,v)]
                diff = low = high = 0
                for c in (a,b):
                    J = ix[c]
                    l = sum(i<u for i in J)
                    r = sum(i>v for i in J)
                    diff += l-r
                    for z,cut in [(u,l),(v,s-r)]:
                        if cut: rel.append((J[cut-1],z))
                        if cut<s: rel.append((z,J[cut]))
                    g,G = gap[c]
                    low += 1 if G<u else -1 if G>v else 0
                    high += -1 if g>v else 1 if g<u else 0
                if (low>=0 and diff+low>1) or (high<=0 and diff+high<0):
                    block(0,rel)

            # Exterior DP: longest left-start prefix with the specified
            # current left/right endpoints and last side. A right sentinel
            # permits prefixes consisting of just the first (left) vertex.
            states = [(-1,n,())]
            bestR = [() for _ in w]
            for i in range(n):
                bestL = (i,)
                states.append((i,n,bestL))
                for j in range(n-1,i,-1):
                    if not blue(w[i],w[j]): continue
                    right = bestL+(j,)
                    left = bestR[j]+(i,) if bestR[j] else ()
                    states.append((i,j,right))
                    if left: states.append((i,j,left))
                    if len(left)>len(bestL): bestL = left
                    if len(right)>len(bestR[j]): bestR[j] = right

            # Complete a prefix by the entire surviving interior of a
            # saturated clique. The two guard gaps in the interval supply
            # 2m more clique vertices in every lift.
            for C in Csets:
                ab = [a for a in C if a in core]
                g = min(gap[a][0] for a in ab)
                G = max(gap[a][1] for a in ab)
                Z = [i for i in range(n) if w[i] in C]
                for i,j,p in states:
                    if not p or i>g or j<G or w[p[-1]] not in C: continue
                    inside = [u for u in Z if i<u<j]
                    if len(p)+len(inside)<q+1: continue
                    rel = chain(p)
                    for a in ab:
                        rel.extend([(i,gap[a][0]),(gap[a][1],j)])
                    for a in C:
                        J = [u for u in inside if w[u]==a]
                        if J: rel.extend([(i,J[0]),(J[-1],j)])
                    block(1,rel)

            # Disjoint blue guard gaps: insert all m low/high pairs
            # between a compatible exterior prefix and interior suffix.
            L = [[() for _ in w] for _ in w]
            R = [[() for _ in w] for _ in w]
            for i in reversed(range(n)):
                L[i][i] = R[i][i] = (i,)
                for j in range(i+1,n):
                    l,r = L[i][j-1], R[i+1][j]
                    if blue(w[i],w[j]):
                        if 1+len(R[i+1][j])>len(l): l = (i,)+R[i+1][j]
                        if 1+len(L[i][j-1])>len(r): r = (j,)+L[i][j-1]
                    L[i][j],R[i][j] = l,r
            for a in core:
                for b in core:
                    g,G = gap[a]
                    h0,H = gap[b]
                    if G>=h0 or not blue(a,b): continue
                    tails = [
                        max([()]+[L[z][h0] for z in range(G,h0+1) if blue(b,w[z])],key=len),
                        max([()]+[R[G][z] for z in range(G,h0+1) if blue(a,w[z])],key=len)]
                    for i,j,p in states:
                        if i>g or j<H: continue
                        odd = len(p)%2
                        if p and not blue(w[p[-1]],b if odd else a): continue
                        tail = tails[odd]
                        if len(p)+len(tail)<q+1: continue
                        rel = chain(p)+chain(tail)+[(i,g),(H,j),(G,h0)]
                        if tail: rel.extend([(G,min(tail)),(max(tail),h0)])
                        block(2,rel)
            if not seen:
                print("UNBLOCKED PROFILE (not a counterexample)",s,h,
                      ''.join(map(str,w)),"models",models,"blocks",counts,flush=True)
                return False
        print("budget",s,h,"models",models,"blocks",counts,flush=True)
        return False

for s,h,seconds in [(2,1,20),(3,1,25),(3,2,25),(4,2,50),(5,2,60),(6,3,75)]:
    if projected(s,h,seconds): break
```
