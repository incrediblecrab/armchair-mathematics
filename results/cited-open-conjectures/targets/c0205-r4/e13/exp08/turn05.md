```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

start = monotonic()
I = range(9)
F = 511
pc = int.bit_count
B = tuple(x | (1 << i) for i, x in enumerate((164,305,168,338,329,196,148,38,11)))
def tr(a, n):
    return tuple(sum(((v >> j) & 1) << i for i,v in enumerate(a)) for j in range(n))
U = tuple(B[i] for i in I if i not in (1,3,4))
Ut = tr(U,9)
Vt = tuple(tr(B,9)[j] for j in I if j not in (2,5,7))
V = tr(Vt,9)
du, dv = tuple(map(pc,Ut)), tuple(map(pc,V))
ix = [tuple(i for i in I if s >> i & 1) for s in range(512)]
def margins(a):
    return tuple(sorted((v for v in a if v),reverse=True))

@lru_cache(None)
def fit(inside,outside,other,cj,w):
    # e has already used one unit of row i and column j. Inside
    # rows may use at most w-1 other columns. WLOG take the largest:
    # transfer inside neighbors from a smaller used column to a larger
    # unused one, swapping outside entries to preserve both margins.
    if w < 1:
        return False
    q = min(w-1,len(other))
    a = list(other[:q])
    for r in inside:
        a.sort(reverse=True)
        if r > len(a) or a[r-1] == 0:
            return False
        for k in range(r):
            a[k] -= 1
    cs = (*a,*other[q:],cj-1)
    return sum(outside)==sum(cs) and all(sum(outside[:k])<=sum(min(k,v) for v in cs)
                                      for k in range(1,len(outside)+1))

@lru_cache(None)
def shores(fixed,r,cs):
    # For each possible (i, degree(j)), masks that can witness ij with
    # only these nine rows. This prefilter ignores the LL total.
    ans = {(i,d): [] for i in I for d in set(cs)}
    others = {}
    for d in set(cs):
        a = list(cs)
        a.remove(d)
        others[d] = margins(a)
    for s in range(1,512):
        inds = ix[s]
        u = 0
        for h in inds:
            u |= fixed[h]
        w = len(inds)+3-pc(u)
        if w < 1:
            continue
        outside = margins(r[h] for h in ix[F^s])
        for i in inds:
            if not r[i]:
                continue
            inside = margins(r[h]-(h==i) for h in inds)
            for d,other in others.items():
                if d and d <= 10-len(inds) and fit(inside,outside,other,d,w):
                    ans[i,d].append((s,w))
    return ans

def exact(solver,lits,k):
    for t in combinations(lits,k+1):
        solver.add_clause([-x for x in t])
    for t in combinations(lits,len(lits)-k+1):
        solver.add_clause(list(t))

def run(L,i0,ex,r,c,t):
    E = [[1+9*i+j for j in I] for i in I]
    HH = [(i,j) for i in I if i!=i0 and r[i] for j in I if not (L>>j&1) and c[j]]
    with Solver(name='g4') as sl:
        for i in I:
            exact(sl,E[i],r[i])
        for j in I:
            exact(sl,[E[i][j] for i in I],c[j])
        exact(sl,[E[i0][j] for j in ix[L]],t)
        if not sl.solve():
            return 'margin-infeasible',0
        A = shores(V,r,margins(c))
        D = shores(Ut,c,margins(r))
        dom = {(i,j):(A[i,c[j]],D[j,r[i]]) for i,j in HH}
        for (i,j),(a,b) in dom.items():
            if not a and not b:
                sl.add_clause([-E[i][j]])
        if not sl.solve():
            return 'no individual-support completion',0

        last = 81
        def var():
            nonlocal last
            last += 1
            return last
        gates = {}
        def gate(side,s,w):
            k = side,s
            if k not in gates:
                g = gates[k] = var()
                ds = r if side else c
                cols = []
                for j in I:
                    if ds[j]:
                        y = var()
                        cols.append(y)
                        for h in ix[s]:
                            sl.add_clause([-g,-(E[j][h] if side else E[h][j]),y])
                for a in combinations(cols,w+1):
                    sl.add_clause([-g,*(-x for x in a)])
            return gates[k]
        for (i,j),opts in dom.items():
            sels = []
            for side,items in enumerate(opts):
                h0 = j if side else i
                for s,w in items:
                    y = var()
                    sels.append(y)
                    sl.add_clause([-y,gate(side,s,w)])
                    for h in ix[s^(1<<h0)]:
                        sl.add_clause([-y,-(E[i][h] if side else E[h][j])])
            sl.add_clause([-E[i][j],*sels])

        # All C-entry witnesses are covered above: if a size-sum-13
        # witness uses top rows A and right columns W, both nonempty,
        # zero crossings in U,V give |A|+|Z_left| <= 6 and
        # |W|+|T_bottom| <= 6. The same argument for an empty
        # rectangle makes the two one-sided expansion tests exhaustive.
        cuts = 0
        while sl.solve():
            pos = set(x for x in sl.get_model() if x>0)
            C = tuple(sum(1<<j for j in I if E[i][j] in pos) for i in I)
            violated = False
            for side,(arr,fixed) in enumerate(((C,V),(tr(C,9),Ut))):
                nc,nf = [0]*512,[0]*512
                for s in range(1,512):
                    b = s & -s
                    h = b.bit_length()-1
                    nc[s] = nc[s^b] | arr[h]
                    nf[s] = nf[s^b] | fixed[h]
                    if pc(nc[s])+pc(nf[s]) < pc(s)+3:
                        sl.add_clause([(E[j][i] if side else E[i][j])
                                       for i in ix[s] for j in ix[F^nc[s]]])
                        cuts += 1
                        violated = True
            if not violated:
                print("full-marking candidate",L,i0,ex,C,flush=True)
                return 'candidate',cuts
        return 'no simultaneous marking',cuts

stats = Counter()
cuts = 0
done = True
for L in (s for s in range(512) if pc(s)==2):
    for i0 in I:
        t = 5-sum(du[j] for j in ix[L])-dv[i0]
        r = tuple(5-(i==i0)-dv[i] for i in I)
        if not 0<=t<=2 or min(r)<0:
            continue
        for ex in ix[F^L]:
            c = tuple(5-((L>>j)&1)+(j==ex)-du[j] for j in I)
            if min(c)<0:
                continue
            if monotonic()-start > 260:
                done = False
                break
            status,ncuts = run(L,i0,ex,r,c,t)
            stats[status] += 1
            cuts += ncuts
        if not done:
            break
    if not done:
        break
print("independent direct tight-set search; complete:",done,"label counts:",dict(stats),
      "empty-rectangle cuts:",cuts,"seconds:",round(monotonic()-start,1))
```
