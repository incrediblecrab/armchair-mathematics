```python
from itertools import combinations
from functools import lru_cache
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Last two 29-gap splits, in the reflected convention of turn 18.
# Physical order: merge(X,L), B, E[0:9], A, U. Y=U+L clockwise
# from A. All X see A only, all Y see B only, and the exceptional
# exterior vertex sees A but not B. Only the merge and Z are unknown.
start = monotonic()

def run(y, stop):
    X = list(range(14))
    L = list(range(14,29-y))
    B = len(X)+len(L)
    E = list(range(B+1,B+10))
    A = B+10
    U = list(range(A+1,40))
    tail = [B]+E+[A]+U
    Y = U+L
    J = X+Y
    V = list(range(40))
    pairs = list(combinations(V,2))
    pool, f = IDPool(), []
    def var(*k): return pool.id(k)
    def neg(t): return not t if type(t) is bool else -t
    def emit(*ls):
        if any(t is True for t in ls): return
        s = {t for t in ls if t is not False}
        if not any(-t in s for t in s): f.append(sorted(s))
    @lru_cache(None)
    def join(ls):
        t = var("OR",ls)
        f.append([-t]+list(ls))
        f.extend([[-j,t] for j in ls])
        return t
    def OR(*ls):
        if any(t is True for t in ls): return True
        s = {t for t in ls if t is not False}
        if any(-t in s for t in s): return True
        if not s: return False
        return next(iter(s)) if len(s)==1 else join(tuple(sorted(s)))
    def AND(*ls): return neg(OR(*(neg(t) for t in ls)))
    def card(ls,k,lower=False):
        ls = list(ls)
        k -= sum(t is True for t in ls)
        ls = [t for t in ls if type(t) is not bool]
        if (lower and k<=0) or (not lower and k>=len(ls)): return
        if (lower and k>len(ls)) or (not lower and k<0):
            f.append([]); return
        if (lower and k==len(ls)) or (not lower and k==0):
            f.extend([[t if lower else -t] for t in ls]); return
        op = CardEnc.atleast if lower else CardEnc.atmost
        f.extend(op(lits=ls,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses)
    def exact(ls,k):
        ls = list(ls); card(ls,k); card(ls,k,True)
    def before(i,j):
        if i in X and j in L: return var("X before L",i,j)
        if i in L and j in X: return -var("X before L",j,i)
        return i<j
    def x(i,j):
        if i==A or j==A:
            w = j if i==A else i
            return w==B or w in X or w in E
        if i==B or j==B:
            w = j if i==B else i
            if w not in E: return w in Y
        return var("blue",min(i,j),max(i,j))
    for k,i in enumerate(X):
        for h,j in enumerate(L):
            t = before(i,j)
            if k: emit(-t,before(X[k-1],j))
            if h+1<len(L): emit(-t,before(i,L[h+1]))
            emit(-t,neg(x(i,j)))
    exact((x(B,e) for e in E),8)
    for i in J+E: exact((neg(x(i,j)) for j in V if i!=j),14)

    # Every common exterior edge s<t gives the blue three-edge chain
    # t,A,...,B or A,...,B,s in the corresponding rank argument.
    common = {(i,j):AND(x(B,i),x(B,j),x(i,j)) for i,j in combinations(E,2)}
    emit(*common.values())
    src = {i:OR(*(t for (a,b),t in common.items() if a==i)) for i in E}
    snk = {i:OR(*(t for (a,b),t in common.items() if b==i)) for i in E}
    for i in E: emit(neg(src[i]),neg(snk[i]))
    for flags,pop,is_src in ((src,X,True),(snk,Y,False)):
        sees = {i:OR(*(AND(flags[e],x(e,i)) for e in E)) for i in J}
        card((sees[i] for i in pop),8)
        for i in J:
            for j in J:
                if i==j: continue
                cw = (i in U) if ((i in U)!=(j in U)) else before(i,j)
                if is_src and i in X: emit(neg(cw),neg(sees[j]),neg(x(i,j)))
                if not is_src and j in Y: emit(neg(cw),neg(sees[i]),neg(x(i,j)))

    # Red degrees give e_R=281, hence exactly 3 holes in either complete
    # peeling schedule. B alone has four row slots but just one red
    # neighbor to its right. ALL other slots fill. Encode the nested
    # available-seat bounds for every owner, including owners in the
    # unknown merge. pref(i,k) means physical position of i is <k.
    def pref(i,k):
        if i in tail: return i<k
        ch,other = (X,L) if i in X else (L,X)
        j = k-ch.index(i)-1
        if j<0: return False
        if j>=len(other): return True
        return before(i,other[j])
    def thresholds(ls,n):
        r = [True]+[False]*n
        for t in ls:
            if t is False: continue
            r = [True]+[OR(r[k],AND(t,r[k-1])) for k in range(1,n+1)]
        return r
    for i in V:
        for row in (False,True):
            if row and i==B: continue
            for t in range(4):
                avail = []
                for j in V:
                    if i==j: continue
                    side = before(i,j) if row else before(j,i)
                    seat = pref(j,40-t) if row else neg(pref(j,t))
                    avail.append(AND(side,seat,neg(x(i,j))))
                th = thresholds(avail,4-t)
                for k in range(1,5-t):
                    s = k+t
                    enough = (AND(neg(pref(i,s-1)),pref(i,40-s)) if row else
                              AND(neg(pref(i,s)),pref(i,41-s)))
                    emit(neg(enough),th[k])
    # Explicit boundary cliques aid unit propagation.
    for i,j in combinations(U[-5:],2): emit(neg(x(i,j)))
    for i,j in combinations(X[:5]+L[:5],2):
        emit(neg(pref(i,5)),neg(pref(j,5)),neg(x(i,j)))

    # Rank all nine exterior neighborhoods including Z, not only the two
    # selected high vertices. In the clockwise orientation a common
    # source has ranks (2,3) at A,B, and a sink has ranks (1,2).
    # All rank capacities, including those for the flanks, follow from
    # the red K10 obstruction. Unoccupied vertices get no rank.
    for z in E+[A,B]:
        rev = z==B
        def cw(i,j):
            # z is in the fixed suffix, so the two comparisons to z
            # below are constants even for an unknown-merge vertex.
            p,q = before(i,z),before(j,z)
            assert type(p) is bool and type(q) is bool
            return before(i,j) if p==q else not p
        def prec(i,j): return cw(j,i) if rev else cw(i,j)
        rk = {}
        for i in V:
            if i==z: continue
            ls = [var("rank",z,i,r) for r in range(3)] if x(z,i) is not False else [False]*3
            rk[i] = ls
            emit(neg(x(z,i)),*ls)
            for u in ls: emit(neg(u),x(z,i))
            for u,w in combinations(ls,2): emit(neg(u),neg(w))
        if z in E:
            for flag,ra,rb in ((src[z],1,2),(snk[z],0,1)):
                emit(neg(flag),rk[A][ra]); emit(neg(flag),rk[B][rb])
        else: emit(rk[B if z==A else A][0])
        for r in range(3):
            ls = [t[r] for t in rk.values()]
            card(ls,9); card(ls,7 if z in E else 6,True)
        for i in rk:
            for j in rk:
                if i==j: continue
                g = prec(i,j)
                if g is False: continue
                for r in range(3):
                    for s in range(r+1):
                        emit(neg(g),neg(x(i,j)),neg(rk[i][r]),neg(rk[j][s]))
        for pivot in [u for u in (A,B,E[4]) if u!=z]:
            left = [i for i in rk if i!=pivot and prec(i,pivot) is True]
            right = [i for i in rk if i==pivot or prec(pivot,i) is True]
            for lo,hi in combinations(range(3),2):
                card([rk[i][hi] for i in left]+[rk[i][lo] for i in right],9)

    # Exact blue five-perimeter avoidance, with actual physical triples.
    for b in V:
        for i in V:
            if i==b or before(i,b) is False: continue
            for j in V:
                if j==b or j==i or before(b,j) is False or before(i,j) is False: continue
                g = [neg(before(i,b)),neg(before(b,j))]
                emit(*g,neg(x(i,b)),neg(x(b,j)),var("two",i,j))
                emit(*g,-var("two",i,b),-var("two",b,j),neg(x(i,j)))

    # Exact reflective red recurrence. Scan potential inner endpoints in
    # each chain from the pivot outward. An accumulated state is usable
    # only if its inner endpoint precedes the proposed outer endpoint in
    # that direction. Physical distance bounds remove impossible states.
    bounds = {i:(i,i) for i in tail}
    for ch,other in ((X,L),(L,X)):
        bounds.update({i:(k,k+len(other)) for k,i in enumerate(ch)})
    def state(a,b,h):
        if x(a,b) is True: return False
        if h==1: return neg(x(a,b))
        if max(bounds[a][1]-bounds[b][0],bounds[b][1]-bounds[a][0])<h: return False
        return var("alt",a,b,h)
    for b in V:
        for leftward in (True,False):
            def cmp(i,j): return before(i,j) if leftward else before(j,i)
            for ch in (X,L,tail):
                seq = [i for i in (ch[::-1] if leftward else ch)
                       if i!=b and cmp(i,b) is not False]
                last = [False]*8
                acc = []
                for i in seq:
                    last = [OR(u,AND(cmp(i,b),state(b,i,h)))
                            for h,u in enumerate(last,1)]
                    acc.append(last)
                for a in V:
                    if a==b or x(a,b) is True or cmp(a,b) is False: continue
                    opts = [(k,cmp(a,i)) for k,i in enumerate(seq) if i!=a]
                    fixed = max((k for k,t in opts if t is True),default=-1)
                    for k,g in opts:
                        if k<fixed or g is False: continue
                        for h,u in enumerate(acc[k],1):
                            emit(neg(g),x(a,b),neg(u),state(a,b,h+1) if h<8 else False)

    def verify(model):
        yes = {t for t in model if t>0}
        def holds(t): return t if type(t) is bool else (abs(t) in yes)==(t>0)
        order = sorted(V,key=lambda j:sum(holds(before(i,j)) for i in V if i!=j))
        assert all(holds(before(i,j)) for i,j in combinations(order,2))
        rows = [sum(1<<j for j in V if i!=j and holds(x(order[i],order[j]))) for i in V]
        def blue(i,j): return rows[i]>>j&1
        @lru_cache(None)
        def count(i,j,h,r):
            if j-i<h or blue(i,j): return 0
            if h==1: return 1
            return sum(count(i,k,h-1,0) if r else count(k,j,h-1,1) for k in range(i+1,j))
        I,R = [sum(count(i,j,9,r) for i,j in pairs) for r in (0,1)]
        C = sum(all(blue(q[h-1],q[h]) for h in range(5)) for q in combinations(V,5))
        print("physical blue rows",rows,"independent (I,R,C)",(I,R,C),flush=True)
        assert not(I or R or C)
        raise SystemExit

    print("early Y",y,"variables / clauses",pool.top,len(f),flush=True)
    pending = set(E)
    with Solver(name="g4",bootstrap_with=f) as s:
        for budget in (300,1200,4500,16000,60000):
            if monotonic()>=stop: break
            s.conf_budget(budget)
            ans = s.solve_limited()
            if ans is True: verify(s.get_model())
            if ans is False: pending.clear(); break
            for z in sorted(pending):
                if monotonic()>=stop: break
                s.conf_budget(budget)
                ans = s.solve_limited(assumptions=[neg(x(B,z))])
                if ans is True: verify(s.get_model())
                if ans is False:
                    pending.remove(z); s.add_clause([x(B,z)])
            print("budget",budget,"excluded Z seats",9-len(pending),"/ 9",flush=True)
            if not pending: break
    join.cache_clear()
    print("early Y",y,"remaining zero-based exterior exception indices",
          sorted(E.index(i) for i in pending),flush=True)
    return len(pending)

r8 = run(8,start+127)
r9 = run(9,start+255)
print("remaining 29-gap exception seats at early Y=8,9:",r8,r9)
```
