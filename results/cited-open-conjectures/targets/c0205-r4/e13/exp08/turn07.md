```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import ITotalizer

start = monotonic()
pc = int.bit_count
I = range(9)
F = 511
B = tuple(x | 1<<i for i,x in enumerate((164,305,168,338,329,196,148,38,11)))
def tr(a,n):
    return tuple(sum(((v>>j)&1)<<i for i,v in enumerate(a)) for j in range(n))
U = tuple(B[i] for i in I if i not in (1,3,4))
Vt = tuple(tr(B,9)[j] for j in I if j not in (2,5,7))
Ut,V = tr(U,9),tr(Vt,9)
du,dv = tuple(map(pc,Ut)),tuple(map(pc,V))
ix = [tuple(i for i in I if s>>i&1) for s in range(512)]
def unions(a):
    d = [0]*(1<<len(a))
    for s in range(1,len(d)):
        h = s&-s
        d[s] = d[s^h] | a[h.bit_length()-1]
    return d
def sig(ds):
    return tuple(sorted(filter(None,ds),reverse=True))

# Hall screen independently of the earlier greedy margin calculation.
# After reserving ij, inside rows can use at most w-1 other columns.
# For a inside and b outside rows the cut contribution gained by
# allowing a column inside is min(d,a+b)-min(d,b), increasing in d.
# Thus the largest w-1 capacities maximize every Hall RHS at once.
@lru_cache(None)
def hall(inside,outside,other,d,w):
    yes = other[:w-1]
    no = other[w-1:]+(d-1,)
    for a in range(len(inside)+1):
        for b in range(len(outside)+1):
            if sum(inside[:a])+sum(outside[:b]) > (
                sum(min(x,a+b) for x in yes)+sum(min(x,b) for x in no)):
                return False
    return True

@lru_cache(None)
def options(fixed,r,ds):
    nf = unions(fixed)
    out = {(i,d):[] for i in I for d in set(ds)}
    for d in set(ds):
        other = list(ds)
        other.remove(d)
        other = tuple(other)
        for s in range(1,512):
            w = pc(s)+3-pc(nf[s])
            if w<=0 or d-1>9-pc(s):
                continue
            outside = sig(r[h] for h in ix[F^s])
            for i in ix[s]:
                if not 1<=r[i]<=w:
                    continue
                inside = sig(r[h]-(h==i) for h in ix[s])
                if inside and inside[0]>=w:
                    continue
                if hall(inside,outside,other,d,w):
                    out[i,d].append((s,w))
    return out

def exact(sl,x,k):
    for t in combinations(x,k+1):
        sl.add_clause([-v for v in t])
    for t in combinations(x,len(x)-k+1):
        sl.add_clause(list(t))

best = -1
record = None
stats = Counter()

def optimize(L,i0,ex,r,c,t):
    global best,record
    E = tuple(tuple(1+9*i+j for j in I) for i in I)
    H = F^L
    last = 81
    def var():
        nonlocal last
        last+=1
        return last
    with Solver(name='g4') as sl:
        for i in I:
            exact(sl,E[i],r[i])
        for j in I:
            exact(sl,[E[i][j] for i in I],c[j])
        exact(sl,[E[i0][j] for j in ix[L]],t)

        # One mixed diagonal for this very C.
        mr,mc = [[] for _ in range(15)],[[] for _ in range(15)]
        mvars = {}
        for i in range(15):
            allowed = U[i] if i<6 else (F | (V[i-6]<<9))
            for j in range(15):
                if not (allowed>>j&1) or ((i<6 or i==6+i0)==(j>=9 or bool(L>>j&1))):
                    continue
                y = mvars[i,j] = var()
                mr[i].append(y)
                mc[j].append(y)
                if i>=6 and j<9:
                    sl.add_clause([-y,E[i-6][j]])
        for g in mr+mc:
            exact(sl,g,1)

        A = options(V,r,sig(c))
        Z = options(Ut,c,sig(r))
        gates = {}
        def gate(side,s,w):
            k = side,s
            if k not in gates:
                g = gates[k] = var()
                ys = []
                for j,v in enumerate(r if side else c):
                    if v:
                        y = var()
                        ys.append(y)
                        for h in ix[s]:
                            sl.add_clause([-g,-(E[j][h] if side else E[h][j]),y])
                for group in combinations(ys,w+1):
                    sl.add_clause([-g,*(-x for x in group)])
            return gates[k]

        rewards = []
        for i in I:
            if i==i0 or not r[i]:
                continue
            for j in ix[H]:
                if not c[j]:
                    continue
                sels = []
                for side,items in enumerate((A[i,c[j]],Z[j,r[i]])):
                    h0 = j if side else i
                    for s,w in items:
                        y = var()
                        sels.append(y)
                        sl.add_clause([-y,gate(side,s,w)])
                        for h in ix[s^(1<<h0)]:
                            sl.add_clause([-y,-(E[i][h] if side else E[h][j])])
                if sels:
                    p = var()
                    rewards.append(p)
                    sl.add_clause([-p,E[i][j]])
                    sl.add_clause([-p,*sels])
        if len(rewards)<=best:
            return True
        tot = ITotalizer(lits=[-p for p in rewards],top_id=last,
                         ubound=len(rewards)) if rewards else None
        try:
            if tot is not None:
                sl.append_formula(tot.cnf.clauses)
            while best<min(13,len(rewards)):
                if monotonic()-start>252:
                    return False
                target = best+1
                assumptions = [] if target==0 else [-tot.rhs[len(rewards)-target]]
                sl.conf_budget(20000)
                sat = sl.solve_limited(assumptions=assumptions)
                if sat is None:
                    continue
                if not sat:
                    break
                pos = set(x for x in sl.get_model() if x>0)
                C = tuple(sum(1<<j for j in I if E[i][j] in pos) for i in I)
                mat = U+tuple(C[i] | (V[i]<<9) for i in I)
                fail = False
                for side,(arr,fixed) in enumerate(((C,V),(tr(C,9),Ut))):
                    nc,nf = unions(arr),unions(fixed)
                    for s in range(1,512):
                        if pc(nc[s])+pc(nf[s]) < pc(s)+3:
                            sl.add_clause([(E[j][i] if side else E[i][j])
                                           for i in ix[s] for j in ix[F^nc[s]]])
                            stats['expansion cuts']+=1
                            fail = True
                if fail:
                    continue
                # Independently score the solution using all row shores,
                # not the SAT-selected rewards or their witness domains.
                u = unions(mat)
                marks = [0]*15
                for s in range(1,1<<15):
                    if pc(s)>12:
                        continue
                    assert pc(u[s])>=pc(s)+3
                    if pc(u[s])==pc(s)+3:
                        rem = s
                        while rem:
                            b = rem&-rem
                            i = b.bit_length()-1
                            marks[i] |= mat[i]&~u[s^b]
                            rem ^= b
                score = sum(pc(marks[6+i]&H) for i in I if i!=i0)
                assert target<=score<=13
                diag = tuple(next(j for j in range(15) if mvars.get((i,j)) in pos)
                             for i in range(15))
                assert len(set(diag))==15
                best = score
                record = (L,i0,ex,C,mat,diag)
                stats['incumbents']+=1
        finally:
            if tot is not None:
                tot.delete()
    return True

complete = True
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
            if monotonic()-start>252 or not optimize(L,i0,ex,r,c,t):
                complete = False
                break
            stats['labels finished']+=1
        if not complete:
            break
    if not complete:
        break
print("maximum marked HH in the surviving deletion pair; complete, best, stats, seconds:",
      complete,best,dict(stats),round(monotonic()-start,1))
if record:
    L,i0,ex,C,mat,diag = record
    D = tuple(sum(1<<j for j in range(15) if i!=j and mat[i]>>diag[j]&1)
              for i in range(15))
    universe = (1<<15)-1
    alive = [universe^sum(1<<i for i in z) for k in range(3)
             for z in combinations(range(15),k)]
    def allreach(rows,v):
        reached = frontier = v&-v
        while frontier:
            z = 0
            while frontier:
                h = frontier&-frontier
                z |= rows[h.bit_length()-1]
                frontier ^= h
            frontier = z&v&~reached
            reached |= frontier
        return reached==v
    def passes(rows):
        rt = tr(rows,15)
        return sum(allreach(rows,v) and allreach(rt,v) for v in alive)
    sc = passes(D)
    dispensable = []
    for i in range(15):
        for j in range(15):
            if D[i]>>j&1:
                h = list(D)
                h[i] ^= 1<<j
                if passes(h)==121:
                    dispensable.append((i,j))
    assert sc==121 and len(dispensable)==13-best
    print("attainer L-mask, low bottom index, exceptional column, C masks, diagonal:",
          L,i0,ex,C,diag)
    print("contracted row masks:",D)
    print("strong deletions passed, arc count, dispensable arcs:",
          sc,sum(map(pc,D)),dispensable)
```
