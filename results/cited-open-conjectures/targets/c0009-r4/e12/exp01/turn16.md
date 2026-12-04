```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# In the unresolved zero-slack 29-gap branches, A,B have degree 24
# and EVERY other vertex has degree 25. Three holes are forced at one
# flank. Instead of ranking only A and B, rank all 40 neighborhoods.
# The additional slot inequalities below refer to the physical cut.
start = monotonic()
A,B = 0,30
J,E = list(range(1,30)),list(range(31,40))
pairs = list(combinations(range(40),2))

def run(inside,cut,p,y,ez,stop):
    lin = [(cut+i)%40 for i in range(40)]
    pos = {z:i for i,z in enumerate(lin)}
    pool,f = IDPool(),[]
    def v(*k): return pool.id(k)
    def x(i,j): return v("blue",min(i,j),max(i,j))
    def card(ls,k,lower=False):
        ls=list(ls)
        if (lower and k<=0) or (not lower and k>=len(ls)): return
        if (lower and k>len(ls)) or (not lower and k<0):
            f.append([]); return
        if (lower and k==len(ls)) or (not lower and k==0):
            f.extend([[i if lower else -i] for i in ls]); return
        op=CardEnc.atleast if lower else CardEnc.atmost
        f.extend(op(lits=ls,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses)
    def exact(ls,k):
        ls=list(ls); card(ls,k); card(ls,k,True)

    f.append([x(A,B)])
    exc={i:v("exception",i) for i in (J if inside else E)}
    exact(exc.values(),1)
    for i in J:
        f.append([-x(A,i),-x(B,i)])
        if inside:
            f.extend([[x(A,i),x(B,i),exc[i]],[-exc[i],-x(A,i)],[-exc[i],-x(B,i)]])
        else: f.append([x(A,i),x(B,i)])
    for i in E:
        f.append([x(B,i)])
        if inside: f.append([x(A,i)])
        else: f.extend([[x(A,i),exc[i]],[-x(A,i),-exc[i]]])
    exact([x(A,i) for i in J],14 if inside else 15)
    exact([x(B,i) for i in J],14)
    if p is not None:
        pre=list(range(1,cut))
        exact([x(A,i) for i in pre],p)
        exact([x(B,i) for i in pre],y)
        if inside: exact([exc[i] for i in pre],ez)
    for i,j in combinations(J,2):
        f.append([-x(A,i),-x(B,j),-x(i,j)])
    hp=[]
    for i,j in combinations(E,2):
        t=v("common high edge",i,j); hp.append(t)
        f.extend([[-t,x(A,i)],[-t,x(A,j)],[-t,x(i,j)]])
    f.append(hp)
    for z in J+E:
        exact([-x(z,i) for i in range(40) if i!=z],14)

    # In N(z), blue edges strictly increase in rank. Rank capacities
    # are nine, and the total size is known. For any prefix boundary,
    # earlier high ranks followed by later low ranks are a red clique.
    # A monotone C5 contains a forward 4-vertex blue path in the
    # neighborhood of each of its vertices. Thus these rankings alone
    # enforce exact blue avoidance; no five-subset relaxation is used.
    for z in range(40):
        sign=-1 if z==B else 1
        order=[(z+sign*j)%40 for j in range(1,40)]
        ranks=[[v("rank",z,i,r) for i in order] for r in range(3)]
        for k,i in enumerate(order):
            ls=[l[k] for l in ranks]
            f.append([-x(z,i)]+ls)
            for t in ls: f.append([-t,x(z,i)])
            for t,u in combinations(ls,2): f.append([-t,-u])
            if z in (A,B) and i in (A,B): f.append([ls[0]])
        for ls in ranks:
            card(ls,9); card(ls,6 if z in (A,B) else 7,True)
        for i,j in combinations(range(39),2):
            edge=x(order[i],order[j])
            # For blue endpoints, rank increases. These four clauses
            # replace the six forbidden pairs of individual ranks.
            f.extend([[-edge,-ranks[2][i],-x(z,order[j])],
                      [-edge,-ranks[1][i],-x(z,order[j]),ranks[2][j]],
                      [-edge,-ranks[0][j],-x(z,order[i])],
                      [-edge,-ranks[1][j],-x(z,order[i]),ranks[0][i]]])
        if z in E+[A,B]:
            for k in sorted({9,19,29,order.index(A) if A in order else 1,
                             order.index(B) if B in order else 1}):
                for lo,hi in combinations(range(3),2):
                    card(ranks[hi][:k]+ranks[lo][k:],9)

    # At zero slack exactly three slots are empty in EACH schedule.
    # The number of flank red neighbors on each side is independent
    # of the unchosen exception seat (also at the nonwrapping cut 31).
    if p is None:
        avail={(A,False):1,(A,True):14,(B,False):15,(B,True):0}
    else:
        nx=14 if inside else 15
        avail={(A,False):15-y-ez,(A,True):y+ez,
               (B,False):nx-p+int(inside)-ez,(B,True):p+ez}
    for direction in (0,1):
        active={(i,j):-x(lin[i],lin[j]) for i,j in pairs}
        l,r=0,39; schedule=[]; nslots=Counter()
        for h in range(8):
            row=(direction+h)%2==0
            schedule.append((l,r,row))
            for k in range(l if row else l+1,r if row else r+1):
                nslots[lin[k],row]+=1
            if row: r-=1
            else: l+=1
        loss={key:max(0,nslots[key]-a) for key,a in avail.items()}
        assert sum(loss.values())==3,(cut,loss)
        for h,(l,r,row) in enumerate(schedule):
            nxt={}
            slots=([(i,[(i,j) for j in range(r,i,-1)]) for i in range(l,r)] if row
                   else [(j,[(i,j) for i in range(l,j)]) for j in range(l+1,r+1)])
            for owner,ls in slots:
                z=lin[owner]
                # All slots in this suffix need DIFFERENT original red
                # edges; the available sets are nested. This inserts,
                # in particular, the forced boundary cliques as units.
                need=sum(1 for L,R,b in schedule[h:] if b==row and
                         (L<=owner<R if b else L<owner<=R))-loss.get((z,row),0)
                if need>0:
                    card([-x(lin[i],lin[j]) for i,j in ls],need,True)
                seen=active[ls[0]]
                for i,j in ls[1:]:
                    old=active[i,j]
                    if h==7: f.append([-old,-seen])
                    else:
                        keep=v("keep",direction,h,i,j)
                        f.extend([[-keep,old],[-keep,seen],[-old,-seen,keep]])
                        nxt[i,j]=keep
                    u=v("seen",direction,h,i,j)
                    f.extend([[-old,u],[-seen,u],[-u,old,seen]])
                    seen=u
                if loss.get((z,row),0)==0: f.append([seen])
            active=nxt

    def verify(model):
        yes={t for t in model if t>0}
        rows=[sum(1<<j for j in range(40) if i!=j and x(lin[i],lin[j]) in yes)
              for i in range(40)]
        def blue(i,j): return rows[i]>>j&1
        @lru_cache(None)
        def count(i,j,h,r):
            if j-i<h or blue(i,j): return 0
            if h==1: return 1
            return sum(count(i,k,h-1,0) if r else count(k,j,h-1,1)
                       for k in range(i+1,j))
        I,R=[sum(count(i,j,9,r) for i,j in pairs) for r in (0,1)]
        C=sum(all(blue(q[h-1],q[h]) for h in range(5)) for q in combinations(range(40),5))
        print("physical blue rows",rows,"independent (I,R,C)",(I,R,C),flush=True)
        assert not(I or R or C)
        raise SystemExit

    where=list(exc)
    if inside and p is not None: where=[i for i in where if (i<cut)==bool(ez)]
    pending=set(where)
    print("case",inside,cut,p,y,"exception seats",where,"CNF",pool.top,len(f),flush=True)
    with Solver(name="cadical195",bootstrap_with=f) as s:
        for budget in (120,450,1500,5000,18000):
            if monotonic()>stop: break
            s.conf_budget(budget)
            ans=s.solve_limited()
            if ans is True: verify(s.get_model())
            if ans is False: pending.clear(); break
            for z in sorted(pending):
                if monotonic()>stop: break
                s.conf_budget(budget)
                ans=s.solve_limited(assumptions=[exc[z]])
                if ans is True: verify(s.get_model())
                if ans is False:
                    pending.remove(z); s.add_clause([-exc[z]])
            if not pending: break
    print("proved UNSAT",len(where)-len(pending),"/",len(where),
          "unresolved circular exception seats",sorted(pending),flush=True)

cases=[(False,31,None,None,None),(True,7,0,5,1),(True,8,0,6,1),
       (False,20,5,14,0)]
for j,case in enumerate(cases):
    stop=monotonic()+(start+248-monotonic())/(len(cases)-j)
    run(*case,stop)
```
