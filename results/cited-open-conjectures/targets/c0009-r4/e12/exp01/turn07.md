```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.solvers import Solver

# Opposite end of the gap-size range: a 30-seat gap, with NO restriction
# on how many occupants have three contacts. Both flanks must have degree
# 24: each misses 15 outsiders and at least one flank misses every seat.
# Thus every occupant sees exactly one flank, all eight exterior vertices
# see both, and the other two anchors are blue-adjacent degree-25 vertices
# among those eight. Keep the actual linear cut when testing red paths.
start = monotonic()
deadline = start + 248
A,B = 0,31
inside = list(range(1,31))
E = list(range(32,40))
allpairs = list(combinations(E,2))

# Cut-independent exact degree filter on the E ranks. In N(A) read
# clockwise; in N(B) read counterclockwise. In BOTH orders the 15
# exclusive neighbors precede the opposite flank, then come the eight
# common neighbors. The opposite flank has rank 1 because E has a blue
# edge. E has ranks 2/3. A rank-2 common vertex misses >=7 exclusive
# neighbors; rank 3 misses >=max(0,6-number of common rank-3 vertices).
# A blue edge i<j in E needs (lowA,highB) at i and (highA,lowB) at j.
allowed = set()
surviving_masks = 0
hist = Counter()
for la in range(256):
    for lb in range(256):
        out = la & ~lb & 255
        inc = lb & ~la & 255
        if not out or not inc:
            continue
        def reds(j):
            bit = 1<<j
            deg = ((inc >> (j+1)).bit_count() if out & bit else
                   (out & (bit-1)).bit_count() if inc & bit else 0)
            return (7-deg +
                    (7 if la & bit else max(0,la.bit_count()-2)) +
                    (7 if lb & bit else max(0,lb.bit_count()-2)))
        rr = [reds(i) for i in range(8)]
        cost = sum(max(0,r-14) for r in rr)
        if cost>6:
            continue
        edges = [(i+32,j+32) for i,j in combinations(range(8),2)
                 if out>>i&1 and inc>>j&1 and max(rr[i],rr[j])<=14]
        if edges:
            surviving_masks += 1
            hist[cost] += 1
            allowed.update(edges)
print("E rank-mask pairs surviving forced red degrees:",surviving_masks,
      "by minimum exterior deficit:",dict(sorted(hist.items())),
      "eligible high pairs:",len(allowed),"/",len(allpairs),flush=True)

def experiment(cut,stop):
    lin = [(cut+i)%40 for i in range(40)]
    pool,f = IDPool(),[]
    def v(*k): return pool.id(k)
    def x(i,j): return v("blue",min(i,j),max(i,j))
    def card(ls,k,lower=False):
        ls = list(ls)
        if (lower and k<=0) or (not lower and k>=len(ls)): return
        assert 0<=k<=len(ls)
        op = CardEnc.atleast if lower else CardEnc.atmost
        f.extend(op(lits=ls,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses)
    f.append([x(A,B)])
    for e in E: f.extend([[x(A,e)],[x(B,e)]])
    for i in inside:
        f.extend([[x(A,i),x(B,i)],[-x(A,i),-x(B,i)]])
    card([x(A,i) for i in inside],15)
    card([x(B,i) for i in inside],15)
    for i,j in combinations(inside,2):
        f.append([-x(A,i),-x(B,j),-x(i,j)])

    HP = {e:v("high",e) for e in E}
    tag = {p:v("pair",*p) for p in allowed}
    f.append(list(tag.values()))
    for (i,j),q in tag.items():
        f.extend([[-q,x(i,j)],[-q,HP[i]],[-q,HP[j]]])
    debt = []
    for i in range(40):
        rr = [-x(i,j) for j in range(40) if j!=i]
        card(rr,14,True)
        with ITotalizer(lits=rr,ubound=22,top_id=pool.top) as t:
            f.extend(t.cnf.clauses)
            pool.top = t.top_id
            f.append([-t.rhs[22]])
            debt.extend(t.rhs[14:22])
            if i in HP: f.append([-HP[i],-t.rhs[14]])
    card(debt,8)

    # The two flank neighborhoods, including ALL exclusive vertices,
    # have three ranks. Encode two-rank nonincreasing red cliques across
    # several prefix cuts, not just the individual level capacities.
    for z,other,order in ((A,B,inside+[B]+E),
                          (B,A,inside[::-1]+[A]+E[::-1])):
        lev = {(i,r):v("rank",z,i,r) for i in order for r in range(3)}
        for i in order:
            ls = [lev[i,r] for r in range(3)]
            f.append([-x(z,i)]+ls)
            for l in ls: f.append([-l,x(z,i)])
            for l,h in combinations(ls,2): f.append([-l,-h])
        f.append([lev[other,0]])
        for i in E: f.append([-lev[i,0]])
        for r in range(3): card([lev[i,r] for i in order],9)
        for k in (6,12,18,24,30,35):
            for lo,hi in combinations(range(3),2):
                card([lev[i,hi] for i in order[:k]]+
                     [lev[i,lo] for i in order[k:]],9)
        for i,j in combinations(order,2):
            for r in range(3):
                for s in range(r+1):
                    f.append([-lev[i,r],-lev[j,s],-x(i,j)])

    # A sorted blue five-perimeter consists of two consecutive forward
    # two-edge paths and the extreme edge. Circular coordinates are safe
    # for THIS condition; all red constraints below use physical indices.
    for i,j,k in combinations(range(40),3):
        f.extend([[-x(i,j),-x(j,k),v("two",i,k)],
                  [-v("two",i,j),-v("two",j,k),-x(i,k)]])

    # Tight red peeling. Each pass deletes EXACTLY one edge per nonempty
    # row (or column). After eight passes a surviving red edge would
    # extend back through the passes to a red alternating P10. There are
    # 39+...+32=284 possible deletions and >=280 red edges: at most FOUR
    # empty rows/columns over a whole schedule. Use both initial sides.
    for direction in (0,1):
        active = {(i,j):-x(lin[i],lin[j]) for i,j in combinations(range(40),2)}
        l,r = 0,39
        empty = []
        for h in range(8):
            nxt = {}
            rows = (([(i,j) for j in range(r,i,-1)] for i in range(l,r))
                    if (h+direction)%2==0 else
                    ([(i,j) for i in range(l,j)] for j in range(l+1,r+1)))
            for row in rows:
                seen = None
                for i,j in row:
                    old = active[i,j]
                    if seen is None:
                        seen = old
                        continue
                    if h==7:
                        f.append([-old,-seen])
                    else:
                        keep = v("keep",direction,h,i,j)
                        f.extend([[-keep,old],[-keep,seen],[-old,-seen,keep]])
                        nxt[i,j] = keep
                    u = v("seen",direction,h,i,j)
                    f.extend([[-seen,u],[-old,u],[-u,seen,old]])
                    seen = u
                empty.append(-seen)
            active = nxt
            if (h+direction)%2==0: r-=1
            else: l+=1
        card(empty,4)

    def verify(model):
        yes = {p for p in model if p>0}
        rows = [sum(1<<j for j in range(40) if i!=j and x(lin[i],lin[j]) in yes)
                for i in range(40)]
        def blue(i,j): return (rows[i]>>j)&1
        @lru_cache(None)
        def paths(i,j,h,o):
            if j-i<h or blue(i,j): return 0
            if h==1: return 1
            return sum(paths(k,j,h-1,1) if not o else paths(i,k,h-1,0)
                       for k in range(i+1,j))
        I,R = [sum(paths(i,j,9,o) for i,j in combinations(range(40),2))
               for o in (0,1)]
        cyc = sum(all(blue(q[h-1],q[h]) for h in range(5))
                  for q in combinations(range(40),5))
        print("physical blue rows",rows,"independent (I,R,C)",(I,R,cyc),flush=True)
        assert not (I or R or cyc)
        raise SystemExit

    pending = set(allowed)
    # Reflection fixes the centered nonwrapping placement, reversing E.
    if cut==36:
        pending = {p for p in pending if p<=(71-p[1],71-p[0])}
    n = len(pending)
    with Solver(name="g4",bootstrap_with=f) as s:
        for budget in (100,450,1800,8000,20000):
            for p in sorted(pending,key=lambda p:(p[1]-p[0],p)):
                if monotonic()>stop: break
                s.conf_budget(budget)
                ans = s.solve_limited(assumptions=[tag[p]])
                if ans is True: verify(s.get_model())
                if ans is False: pending.remove(p)
            if not pending or monotonic()>stop: break
    print("physical flanks",lin.index(A),lin.index(B),"SAT excluded",n-len(pending),
          "/",n,"remaining E-index pairs",sorted((i-32,j-32) for i,j in pending),
          flush=True)

cuts = [0,39,38,37,36]
for k,cut in enumerate(cuts):
    experiment(cut,monotonic()+(deadline-monotonic())/(len(cuts)-k))
```
