```python
from itertools import combinations as C, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb
from time import monotonic
from pysat.solvers import Solver
import networkx as nx

start = monotonic()
E = list(C(range(12), 2))
idx = {e:i+1 for i,e in enumerate(E)}
cnf = [[idx[a,b],idx[a,c],idx[b,c]] for a,b,c in C(range(12),3)]
cnf += [[-idx[a,f],-idx[b,f],-idx[b,e],-idx[c,e],-idx[c,d]]
        for a,b,c,d,e,f in C(range(12),6)]
models = []
with Solver(name="g4",bootstrap_with=cnf) as g:
    while g.solve():
        m = g.get_model()[:66]
        models.append(sum(1<<i for i,v in enumerate(m) if v>0))
        g.add_clause([-v for v in m])
assert len(models)==301

def graph(mask):
    G = nx.Graph()
    G.add_nodes_from(range(12))
    G.add_edges_from(e for i,e in enumerate(E) if mask>>i&1)
    return G

def rows(G):
    return [sum(1<<w for w in G[v]) for v in range(12)]

def transport(p):
    M = [0]*4096
    for s in range(1,4096):
        bit = s&-s
        M[s] = M[s^bit] | 1<<p[bit.bit_length()-1]
    return M

def maxima(F):
    down = set()
    out = []
    for s in sorted(F,key=int.bit_count,reverse=True):
        if s not in down:
            out.append(s)
            h=s
            while h:
                down.add(h)
                h=(h-1)&s
            down.add(0)
    return out

# For an added vertex and fixed gap, every AP6 through it forbids either
# one neighbour or a pair of neighbours. Compute all maximal allowed sets.
def one_more(mask):
    constraints = [set() for _ in range(13)]
    path = [(0,5),(1,5),(1,4),(2,4),(2,3)]
    for V in C(range(12),5):
        for j in range(6):
            W = V[:j]+(-1,)+V[j:]
            forbid = 0
            for a,b in path:
                x,y = W[a],W[b]
                if x<0 or y<0:
                    forbid |= 1<<max(x,y)
                elif not mask>>(idx[x,y]-1)&1:
                    break
            else:
                lo = 0 if j==0 else V[j-1]+1
                hi = 12 if j==5 else V[j]
                for pos in range(lo,hi+1):
                    constraints[pos].add(forbid)
    allowed = set()
    for K in constraints:
        permitted = [i for i in range(12) if 1<<i not in K]
        G = nx.Graph()
        G.add_nodes_from(permitted)
        G.add_edges_from((a,b) for a,b in C(permitted,2) if (1<<a|1<<b) not in K)
        allowed.update(sum(1<<i for i in X) for X in nx.find_cliques(G))
        allowed.add(0)
    return maxima(allowed)

reps = []
attached = []
cnt = Counter()
for mask in sorted(models):
    G = graph(mask)
    for k,H in enumerate(reps):
        gm = nx.isomorphism.GraphMatcher(G,H)
        if gm.is_isomorphic():
            p = gm.mapping
            break
    else:
        k = len(reps)
        reps.append(G)
        attached.append(set())
        p = dict(enumerate(range(12)))
    mp = transport(p)
    attached[k].update(mp[s] for s in one_more(mask))
    cnt[k] += 1

types = []
for k,H in enumerate(reps):
    gm = nx.isomorphism.GraphMatcher(H,H)
    aut = list(gm.isomorphisms_iter())
    maximal = maxima(attached[k])
    union = set()
    for p in aut:
        mp = transport(p)
        union.update(mp[s] for s in maximal)
    M = maxima(union)
    ok = set()
    for s in M:
        h=s
        while h:
            ok.add(h)
            h=(h-1)&s
    ok.add(0)
    B = rows(H)
    seen = set()
    for i,j in permutations(range(12),2):
        if (i,j) in seen or B[i]>>j&1:
            continue
        L,R,U = B[i]&~B[j],B[j]&~B[i],B[i]&B[j]
        if (L.bit_count(),R.bit_count(),U.bit_count())!=(4,4,2):
            continue
        seen.update((p[i],p[j]) for p in aut)
        seq = [i,j]+[x for h in (L,R,U) for x in range(12) if h>>x&1]
        mp = transport({v:t for t,v in enumerate(seq)})
        D = [mp[B[v]] for v in seq]
        valid = sorted(mp[h] for h in ok)
        blue = sum(1<<t for t,(a,b) in enumerate(E) if D[a]>>b&1)
        types.append((k,i,j,blue,D,valid))
    print("T type, #orders-as-masks, |Aut|, maximal/total feasible T+one neighbour sets:",
          k,cnt[k],len(aut),len(M),len(ok),flush=True)

# For the named profile take T = the common red neighbourhood of roots 2,3.
# Root 2's six-vertex private group has a K5 (anchor + 4 singletons)
# and u of support 02. Root 3's group instead has u of support 13.
# Count the entire 18-vertex local attachment domain *before* full order
# testing, including nonminimal local attachments, so no global blocker is lost.
def domains(D,valid,side,cap):
    eT = sum(x.bit_count() for x in D)//2
    avail = cap-eT-11   # K5 plus the mandatory edge from its anchor to u
    xsets = [h for h in valid if not h&3 and h.bit_count()<=avail]
    allcnt = Counter(h.bit_count() for h in xsets)
    redpairs = [(1<<a)|(1<<b) for a,b in E if not (D[a]>>b&1)]
    @lru_cache(None)
    def multi(hist,n,limit):
        if n==0:
            return (1,)+(0,)*limit
        poly = [[0]*(limit+1) for _ in range(n+1)]
        poly[0][0]=1
        for w,count in hist:
            for j in range(n,0,-1):
                for take in range(1,j+1):
                    dw = take*w
                    if dw>limit:
                        break
                    ways=comb(count+take-1,take)
                    for h in range(limit+1-dw):
                        poly[j][h+dw] += ways*poly[j-take][h]
        return tuple(poly[n])
    hist = tuple(sorted(allcnt.items()))
    total = Counter()
    marginal = set()
    for t in valid:
        if t&3 != 1<<side or t.bit_count()>avail:
            continue
        uncovered = [h for h in redpairs if not t&h]
        covers = Counter(h.bit_count() for h in xsets if all(h&pair for pair in uncovered))
        if not covers:
            continue
        low = min(covers)
        for r in range(1,5):  # r=0 makes a blue K6
            fixed = t.bit_count()+4-r
            free = avail-fixed
            if free<r*low:
                continue
            c1 = multi(tuple(sorted(covers.items())),r,free)
            c2 = multi(hist,4-r,free-r*low)
            for a,na in enumerate(c1):
                if na:
                    for b,nb in enumerate(c2):
                        if nb and a+b<=free:
                            e = eT+11+fixed+a+b
                            total[e] += na*nb
                            marginal.add((e,t))
    return total,Counter(e for e,t in marginal)

pair_totals = Counter()
eligible = []
for k,i,j,blue,D,valid in types:
    eT=blue.bit_count()
    L,lt = domains(D,valid,0,61)
    R,rt = domains(D,valid,1,61)
    # Between the private groups and at the last vertex there must be
    # at least nine blue edges: two anchor edges and the cost-seven
    # (4,4,1) sector. This also follows from l,r>=1, 8-l-r+l*r>=7.
    live = [(a,b) for a in L for b in R if a+b-eT+9<=90]
    for a,b in live:
        pair_totals[eT,a,b] += 1
    if live:
        eligible.append((k,i,j,hex(blue),live))
    print("rooted T",k,i,j,hex(blue),"18-edge counts (left/right; singleton permutations quotiented)",
          sorted((a,L[a],R[a]) for a in L.keys()|R.keys()),
          "at59 distinct u-neighbour masks",lt[59],rt[59],flush=True)

print("rooted T types",len(types),"jointly budget-feasible oriented types per (eT,eL,eR)",
      sorted(pair_totals.items()),flush=True)
print("eligible rooted T canonical label masks and budget pairs",eligible,flush=True)
print("elapsed",round(monotonic()-start,2))
```
