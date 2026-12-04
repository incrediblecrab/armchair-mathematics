```python
from collections import Counter
from itertools import combinations_with_replacement
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, hstack, csr_matrix

# No symmetry of the truth table is assumed. Optimize total width T over
# all false bases and 13-block packs, with NO histogram tie-breaker.
# Track which histograms can still occur at this same minimum.
def replace(h,d,w,a,b):
    if not (1 <= a <= 6 and 1 <= b <= 6):
        return None
    t = list(h)
    for x,s in ((d,-1),(w,-1),(a,1),(b,1)):
        t[x-1] += s
    return tuple(t)

def test(h,live,support,radius,sec):
    widths = [w for w in range(1,7) if h[w-1]]
    kinds = [(w,a) for w in widths for a in range(1,w+1)]
    V = [()]
    for l in range(1,support+1):
        for v in combinations_with_replacement(kinds,l):
            if l > 2 and sum(a for w,a in v) > radius:
                continue
            if all(n <= h[w-1] for w,n in Counter(w for w,a in v).items()):
                V.append(v)
    ids = {v:i for i,v in enumerate(V)}
    def pair(d,k,w,a):
        return ids[tuple(sorted(((d,k),(w,a))))]
    bounds = [(0,1)]*len(V)
    bounds[0] = (0,0)
    for d,k in kinds:
        bounds[ids[((d,k),)]] = (int(k==d),)*2
    R,C,A,b = [],[],[],[]
    def le(terms,rhs):
        for j,c in terms:
            R.append(len(b)); C.append(j); A.append(c)
        b.append(rhs)
    def var(allowed=True):
        j = len(bounds)
        bounds.append((0,int(allowed)))
        return j

    # At false K strictly inside donor D, a row W is dead when ALL
    # shifted subblocks K+A, A subset W, are false. With just one dead
    # row W, transfer K to W. Minimum T forces every other row to be
    # true exactly at its full subset on this shifted axis: a proper
    # true subset would strictly improve the transferred pack.
    # The new receiver W+K is also minimal. Thus W is dead at every
    # nonempty subset of K, not just at K itself.
    dead,unique = {},{}
    for d,k in kinds:
        if k==d: continue
        u = var()  # probability that exactly one other row is dead
        ut,dt = [(u,-1)],[(u,-1)]
        for w in widths:
            m = h[w-1]-int(w==d)
            if not m: continue
            z = dead[d,k,w] = var()
            y = unique[d,k,w] = var(replace(h,d,w,d-k,w+k) in live)
            ut.append((y,m)); dt.append((z,-m))
            le([(y,1),(z,-1)],0)
            le([(z,1),(y,-1),(u,1)],1)
            full = pair(d,k,w,w)
            le([(full,1),(z,1)],1)
            le([(u,1),(y,-1),(full,-1)],0)
            for a in range(1,w):
                le([(pair(d,k,w,a),1),(u,1),(z,1),(y,-1)],1)
            for l in range(1,k):
                le([(y,1),(dead[d,l,w],-1)],0)
        le(ut,0); le([(j,-v) for j,v in ut],0)
        le(dt,-2)  # E[#dead] >= 2 - Pr(unique)

    # At the OLD base, two disjoint true subsets in D union W can
    # replace the two rows. Thus a disjoint list of mixed subsets has
    # at most one true member, except possibly for a complementary
    # pair whose replacement histogram remains live.
    for d,w in combinations_with_replacement(widths,2):
        if d==w and h[d-1]<2: continue
        shapes = [(k,a,pair(d,k,w,a)) for k in range(1,d+1)
                  for a in range(1,w+1)]
        def grow(start,i,j,chosen):
            if len(chosen)>=2:
                whole = i==d and j==w and len(chosen)==2
                t = sum(shapes[chosen[0]][:2])
                if not whole or replace(h,d,w,t,d+w-t) not in live:
                    le([(shapes[z][2],1) for z in chosen],1)
            for z in range(start,len(shapes)):
                k,a,_ = shapes[z]
                if i+k<=d and j+a<=w:
                    grow(z,i+k,j+a,chosen+[z])
        grow(0,0,0,[])

    # Biregular orbit-edge marginals and the two sensitivity caps.
    E = {}
    for i,v in enumerate(V):
        nbr = Counter()
        for w in widths:
            m = h[w-1]-sum(d==w for d,a in v)
            u = tuple(sorted(v+((w,1),)))
            if m and u in ids: nbr[ids[u]] += m*w
        for (d,k),m in Counter(v).items():
            rem = list(v); rem.remove((d,k))
            for a,num in ((k-1,k),(k+1,d-k)):
                u = tuple(sorted(rem+([(d,a)] if a else [])))
                if num and u in ids: nbr[ids[u]] += m*num
        pos,neg = [(i,sum(nbr.values())-6)],[(i,2)]
        for j,num in nbr.items():
            key = tuple(sorted((i,j)))
            if key not in E:
                z = E[key] = var()
                le([(z,1),(i,-1)],0); le([(z,1),(j,-1)],0)
            z = E[key]
            pos.append((z,-num)); neg.extend(((j,num),(z,-num)))
        le(pos,0); le(neg,2)

    M = coo_matrix((A,(R,C)),shape=(len(b),len(bounds)),dtype=np.int64).tocsr()
    N = hstack([M,csr_matrix(-np.ones((len(b),1)))],format='csr')
    r = linprog([0]*len(bounds)+[1],A_ub=N,b_ub=b,
                bounds=bounds+[(0,None)],method='highs',options={'time_limit':sec})
    if r.status!=0: return 'timeout/unknown'
    if r.fun < 1e-9: return 'relaxation feasible'
    den = 10**8
    lam = [max(0,round(-x*den)) for x in r.ineqlin.marginals]
    wt = [0]*len(bounds)
    rhs = 0
    for j,c in enumerate(lam):
        if c:
            rhs += c*b[j]
            for t in range(M.indptr[j],M.indptr[j+1]):
                wt[M.indices[t]] += c*int(M.data[t])
    lhs = sum(c*(lo if c>=0 else hi) for c,(lo,hi) in zip(wt,bounds))
    return 'exact exclusion' if lhs>rhs else 'uncertified'

live = set()
for ws in combinations_with_replacement(range(1,7),13):
    p,T = ws.count(1),sum(ws)
    # Each non-singleton donor coordinate needs a dead row, costing
    # one of the 78-T exterior incidences at original true endpoints.
    if p<=2 and T-p<=78-T:
        live.add(tuple(ws.count(w) for w in range(1,7)))
def total(h):
    return sum(w*n for w,n in enumerate(h,1))
print('initial candidates by minimum T:',sorted(Counter(map(total,live)).items()),flush=True)
start = monotonic()
for support,radius,sec in [(2,0,1),(2,0,1),(3,5,1.8),(3,6,2),(4,6,2)]:
    old = set(live)
    tally = Counter()
    for h in sorted(old,key=lambda h:(total(h),h)):
        if monotonic()-start > 235: break
        ans = test(h,live,support,radius,sec)
        tally[ans] += 1
        if ans=='exact exclusion': live.remove(h)
    print('support/radius',support,radius,dict(tally),'left',len(live),
          'by T',sorted(Counter(map(total,live)).items()),flush=True)
    if monotonic()-start > 235 or not live: break
print('lowest remaining total widths and histograms:',sorted((total(h),h) for h in live)[:16])
```
