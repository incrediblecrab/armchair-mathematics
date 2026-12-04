```python
from itertools import combinations
from functools import lru_cache
from time import monotonic
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Solver

# Continue the 30-seat gap. Exploit the neighborhoods of ALL eight
# exterior vertices, not only those of the two flanks. Circular labels
# A=0, B=31. The cut is used explicitly in both red peeling schedules.
start = monotonic()
A,B = 0,31
J = list(range(1,31))
E = list(range(32,40))

def run(cut, pending, stop):
    lin = [(i+cut)%40 for i in range(40)]
    pool,f = IDPool(),[]
    def v(*k): return pool.id(k)
    def x(i,j): return v("edge",min(i,j),max(i,j))
    def card(ls,k,lower=False,guard=()):
        ls = list(ls)
        if (lower and k<=0) or (not lower and k>=len(ls)): return
        if (lower and k>len(ls)) or (not lower and k<0):
            f.append(list(guard))
            return
        op = CardEnc.atleast if lower else CardEnc.atmost
        enc = op(lits=ls,bound=k,vpool=pool,encoding=EncType.seqcounter)
        f.extend(list(guard)+cl for cl in enc.clauses)
    def either(name,ls):
        t = v(*name)
        f.append([-t]+ls)
        f.extend([[-p,t] for p in ls])
        return t

    f.append([x(A,B)])
    for e in E: f.extend([[x(A,e)],[x(B,e)]])
    for j in J:
        f.extend([[x(A,j),x(B,j)],[-x(A,j),-x(B,j)]])
    for z in (A,B): card([x(z,j) for j in J],15)
    for i,j in combinations(J,2):
        f.append([-x(A,i),-x(B,j),-x(i,j)])
    hi = {e:v("high",e) for e in E}
    tag = {p:v("pair",*p) for p in pending}
    f.append(list(tag.values()))
    for (i,j),q in tag.items():
        f.extend([[-q,x(i,j)],[-q,hi[i]],[-q,hi[j]]])

    debt = []
    for i in range(40):
        if i in (A,B): continue  # Both have deficit exactly one.
        red = [-x(i,j) for j in range(40) if i!=j]
        card(red,14,True)
        with ITotalizer(lits=red,ubound=20,top_id=pool.top) as t:
            f.extend(t.cnf.clauses)
            pool.top = t.top_id
            f.append([-t.rhs[20]])
            debt.extend(t.rhs[14:20])
            if i in hi: f.append([-hi[i],-t.rhs[14]])
    card(debt,6)

    # In the clockwise exterior order there is no blue two-edge path:
    # B,E_i,E_j,E_k,A would close a blue C5. For a source z read N(z)
    # clockwise; for a sink read it counterclockwise. In both cases its
    # exterior neighbors come first, then flank F, interior, flank G.
    # An exterior neighbor -> F -> G fills all three levels. Therefore
    # the exterior neighbors have rank 1, F has rank 2, G has rank 3.
    # Interior F-contacts adjacent to z have rank 3; interior G-contacts
    # adjacent to z have rank 1 or 2. Rank classes are red cliques.
    for z in E:
        flags = []
        for reverse in (False,True):
            F,G = (B,A) if reverse else (A,B)
            order = J[::-1] if reverse else J
            side = [e for e in E if e!=z and ((e<z)==reverse)]
            ez = [x(z,e) for e in side]
            on = either(("direction",z,reverse),ez)
            flags.append(on)
            levels = [[v("r",z,reverse,i,r) for i in order] for r in range(3)]
            for k,i in enumerate(order):
                lo,mid,top = (ls[k] for ls in levels)
                f.extend([[-on,-x(z,i),lo,mid,top],
                          [-top,x(F,i)],[-lo,x(G,i)],[-mid,x(G,i)],[-lo,-mid]])
                for t in (lo,mid,top):
                    f.extend([[-t,on],[-t,x(z,i)]])
                for e in side:
                    f.append([-lo,-x(z,e),-x(e,i)])
            groups = [ez+levels[0],levels[1],levels[2]]
            for ls,cap in zip(groups,(9,8,8)):
                card(ls,cap)
                # With degree 25 only two of the 27 rank slots are empty.
                card(ls,cap-2,True,[-on,-hi[z]])
            for i,j in combinations(range(30),2):
                edge = x(order[i],order[j])
                for r in range(3):
                    for s in range(r+1):
                        f.append([-levels[r][i],-levels[s][j],-edge])
            for k in (8,15,22):
                # Any nonincreasing sequence of ranks is a red clique.
                for lo,up in combinations(range(3),2):
                    card(levels[up][:k]+levels[lo][k:],9)
        f.append([-flags[0],-flags[1]])

    # Tighten both flank rankings too. Every earlier exclusive followed
    # by the opposite flank is in cyclic neighborhood order. That flank
    # has rank 1 because E contains the selected blue edge.
    for z,w,order in ((A,B,J+[B]+E),(B,A,J[::-1]+[A]+E[::-1])):
        lev = [[v("flank",z,i,r) for i in order] for r in range(3)]
        for k,i in enumerate(order):
            ls = [r[k] for r in lev]
            f.append([-x(z,i)]+ls)
            for p in ls: f.append([-p,x(z,i)])
            for p,q in combinations(ls,2): f.append([-p,-q])
            if i==w: f.append([ls[0]])
            if i in E: f.append([-ls[0]])
        for ls in lev: card(ls,9)
        for k in (8,15,23,30,35):
            for lo,up in combinations(range(3),2):
                card(lev[up][:k]+lev[lo][k:],9)
        for i,j in combinations(range(len(order)),2):
            for r in range(3):
                for s in range(r+1):
                    f.append([-lev[r][i],-lev[s][j],-x(order[i],order[j])])

    for i,j,k in combinations(range(40),3):
        f.extend([[-x(i,j),-x(j,k),v("two",i,k)],
                  [-v("two",i,j),-v("two",j,k),-x(i,k)]])

    # Each complete schedule has exactly 284-e_R empty slots.
    # The nonflank degree deficit is 2*e_R-562, hence its sum with
    # the empty slots in BOTH schedules is exactly six. The one-way
    # totalizer thresholds may overstate debt but cannot understate it.
    empties = []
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
        card(empty,3)
        empties.extend(empty)
    card(debt+empties,6)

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
        assert (I,R,cyc)==(0,0,0)
        raise SystemExit

    pending = set(pending)
    initial = len(pending)
    with Solver(name="g4",bootstrap_with=f) as s:
        for budget in (180,800,3000,12000,40000):
            for p in sorted(pending,key=lambda p:(-p[0],p[1]-p[0])):
                if monotonic()>stop: break
                s.conf_budget(budget)
                ans = s.solve_limited(assumptions=[tag[p]])
                if ans is True: verify(s.get_model())
                if ans is False: pending.remove(p)
            print("cut",cut,"budget",budget,"excluded",initial-len(pending),
                  "/",initial,flush=True)
            if not pending or monotonic()>stop: break
    print("cut",cut,"remaining E-index pairs",
          sorted((i-32,j-32) for i,j in pending),flush=True)

run(0,[p for p in combinations(E,2) if p[0]<=34],start+148)
run(16,[p for p in combinations(E,2) if p<=(71-p[1],71-p[0])],start+250)
```
