```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Solver

# Revisit the 29-seat low/low gap in PHYSICAL seats. The exceptional
# vertex is not fixed, even within its wing. Unlike the chain projection,
# impose both exact red peeling schedules on the entire 40-vertex graph.
start = monotonic()
A,B = 0,30
J,E = list(range(1,30)),list(range(31,40))
pairs = list(combinations(range(40),2))
def schedule(d):
    l,r=0,39
    for h in range(8):
        row=(h+d)%2==0
        yield l,r,row
        if row: r-=1
        else: l+=1

def deficiency(cut,avail):
    pos={z:(z-cut)%40 for z in (A,B)}
    D=[]
    for d in (0,1):
        need=Counter()
        for l,r,row in schedule(d):
            for z,k in pos.items():
                need[z,row]+= (l<=k<r if row else l<k<=r)
        D.append({k:max(0,t-avail[k]) for k,t in need.items()})
    return D

todo=[]
for inside,branches in (
    (True,[(0,5,1),(0,6,1),(0,7,1),(0,8,1),(0,9,1),
           (1,7,1),(1,8,0),(1,8,1),(1,9,1)]),
    (False,[(1,8,0),(5,13,0),(5,14,0),(6,13,0),(6,14,0),
            (7,13,0),(7,14,0),(8,14,0),(9,14,0),(13,14,0),(14,14,0)])):
    for p,y,ez in branches:
        m=p+y+ez
        cut=m+1
        nx=14 if inside else 15
        avail={(A,False):15-y-ez,(A,True):y+ez,
               (B,False):nx-p+int(inside)-ez,(B,True):p+ez}
        D=deficiency(cut,avail)
        todo.append((inside,cut,p,y,ez,None,D))

# Also settle which NONWRAPPING cuts even need SAT. Outside exception
# Z misses A by convention. Split on its actual seat until the hole
# bound is evaluated; equivalent surviving seats are grouped in SAT.
nonwrap=Counter()
for inside in (True,False):
    for left in range(10):
        cut=(-left)%40
        for z in ([None] if inside else E):
            zl=int(z is not None and (z-cut)%40 < (A-cut)%40)
            avail={(A,False):zl,(A,True):15-zl,(B,False):15,(B,True):0}
            D=deficiency(cut,avail)
            h=max(sum(t.values()) for t in D)
            nonwrap[inside,h]+=1
            if h<=3:
                todo.append((inside,cut,None,None,None,z,D))
print("nonwrap (exception inside?, minimum holes) frequencies:",
      dict(sorted(nonwrap.items())),flush=True)

# Group branches with identical geometry to share learned clauses.
groups=defaultdict(list)
for inside,cut,p,y,ez,z,D in todo:
    h=max(sum(t.values()) for t in D)
    groups[inside,cut,h].append((p,y,ez,z,D))
print("pending split cases",len(todo),"physical CNFs",len(groups),flush=True)

def experiment(key,branches,stop):
    inside,cut,h=key
    slack=6-2*h
    lin=[(cut+i)%40 for i in range(40)]
    pool,f=IDPool(),[]
    def v(*k): return pool.id(k)
    def x(i,j): return v("blue",min(i,j),max(i,j))
    def card(ls,k,low=False,guard=()):
        ls=list(ls)
        if (low and k<=0) or (not low and k>=len(ls)): return
        if (low and k>len(ls)) or (not low and k<0):
            f.append(list(guard)); return
        if k==0 or k==len(ls):
            f.extend([list(guard)+[i if low else -i] for i in ls]); return
        op=CardEnc.atleast if low else CardEnc.atmost
        enc=op(lits=ls,bound=k,vpool=pool,encoding=EncType.seqcounter)
        f.extend(list(guard)+q for q in enc.clauses)
    def exact(ls,k,g=()):
        ls=list(ls); card(ls,k,guard=g); card(ls,k,True,g)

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
        else: f.extend([[exc[i],x(A,i)],[-exc[i],-x(A,i)]])
    exact([x(A,i) for i in J],14 if inside else 15)
    exact([x(B,i) for i in J],14)
    for i,j in combinations(J,2):
        f.append([-x(A,i),-x(B,j),-x(i,j)])

    debt=[]; high={}
    for i in J+E:
        red=[-x(i,j) for j in range(40) if j!=i]
        card(red,14,True)
        if not slack: card(red,14); continue
        with ITotalizer(lits=red,ubound=14+slack,top_id=pool.top) as t:
            f.extend(t.cnf.clauses); pool.top=t.top_id
            f.append([-t.rhs[14+slack]]); debt.extend(t.rhs[14:14+slack])
            if i in E: high[i]=-t.rhs[14]
    card(debt,slack)
    hp=[]
    for i,j in combinations(E,2):
        t=v("high pair",i,j); hp.append(t)
        f.extend([[-t,x(i,j)],[-t,x(A,i)],[-t,x(A,j)]])
        if slack: f.extend([[-t,high[i]],[-t,high[j]]])
    f.append(hp)

    # Rank the two flank neighborhoods, including the exception if
    # adjacent. The opposite flank precedes the common high edge and
    # therefore has rank one; each common vertex follows that flank.
    for z,w,order in ((A,B,J+[B]+E),(B,A,J[::-1]+[A]+E[::-1])):
        lev={i:[v("rank",z,i,r) for r in range(3)] for i in order}
        for i,ls in lev.items():
            f.append([-x(z,i)]+ls)
            for u in ls: f.append([-u,x(z,i)])
            for u,t in combinations(ls,2): f.append([-u,-t])
            if i==w: f.append([ls[0]])
            if i in E: f.append([-x(A,i),-ls[0]])
        for r in range(3): card([lev[i][r] for i in order],9)
        for i,j in combinations(order,2):
            for r in range(3):
                for s in range(r+1):
                    f.append([-lev[i][r],-lev[j][s],-x(i,j)])

    for i,j,k in combinations(range(40),3):
        f.extend([[-x(i,j),-x(j,k),v("blue two",i,k)],
                  [-v("blue two",i,j),-v("blue two",j,k),-x(i,k)]])

    # An empty slot has a unique owner and pass. For each branch,
    # separate out the forced Hall deficiencies at the flanks rather
    # than letting the solver rediscover that the other slots must fill.
    empties=[defaultdict(list),defaultdict(list)]
    for d in (0,1):
        active={(i,j):-x(lin[i],lin[j]) for i,j in pairs}
        for t,(l,r,row) in enumerate(schedule(d)):
            nxt={}
            slots=([(i,[(i,j) for j in range(r,i,-1)]) for i in range(l,r)] if row
                   else [(j,[(i,j) for i in range(l,j)]) for j in range(l+1,r+1)])
            for owner,ls in slots:
                seen=active[ls[0]]
                for i,j in ls[1:]:
                    old=active[i,j]
                    if t==7: f.append([-old,-seen])
                    else:
                        keep=v("keep",d,t,i,j)
                        f.extend([[-keep,old],[-keep,seen],[-old,-seen,keep]])
                        nxt[i,j]=keep
                    u=v("seen",d,t,i,j)
                    f.extend([[-old,u],[-seen,u],[-u,old,seen]])
                    seen=u
                z=lin[owner]
                empties[d][(z,row) if z in (A,B) else "rest"].append(-seen)
            active=nxt
        card([u for ls in empties[d].values() for u in ls],3)

    tags=[]
    for n,(p,y,ez,z,D) in enumerate(branches):
        t=v("branch",n); tags.append(t); guard=[-t]
        if p is not None:
            prefix=list(range(1,cut))
            exact([x(A,i) for i in prefix],p,guard)
            exact([x(B,i) for i in prefix],y,guard)
            if inside: exact([exc[i] for i in prefix],ez,guard)
        if z is not None: f.append([-t,exc[z]])
        for d,cost in enumerate(D):
            remaining=3-sum(cost.values())
            card(empties[d]["rest"],remaining,guard=guard)
            for k,need in cost.items():
                card(empties[d][k],need+remaining,guard=guard)
    f.append(tags)

    def verify(model):
        yes={t for t in model if t>0}
        rows=[sum(1<<j for j in range(40) if i!=j and x(lin[i],lin[j]) in yes)
              for i in range(40)]
        def blue(i,j): return rows[i]>>j&1
        @lru_cache(None)
        def paths(i,j,h,r):
            if j-i<h or blue(i,j): return 0
            if h==1: return 1
            return sum(paths(i,k,h-1,0) if r else paths(k,j,h-1,1)
                       for k in range(i+1,j))
        I,R=[sum(paths(i,j,9,r) for i,j in pairs) for r in (0,1)]
        C=sum(all(blue(q[h-1],q[h]) for h in range(5)) for q in combinations(range(40),5))
        print("physical blue rows",rows,"independent (I,R,C)",(I,R,C),flush=True)
        assert (I,R,C)==(0,0,0)
        raise SystemExit

    pending=list(range(len(tags)))
    with Solver(name="g4",bootstrap_with=f) as s:
        for budget in (250,1000,4000,16000,40000):
            if monotonic()>=stop: break
            # First try all exceptional seats / multiplicities together.
            s.conf_budget(budget)
            ans=s.solve_limited()
            if ans is True: verify(s.get_model())
            if ans is False: pending=[]; break
            if len(pending)>1:
                for n in pending[:]:
                    if monotonic()>=stop: break
                    s.conf_budget(budget)
                    ans=s.solve_limited(assumptions=[tags[n]])
                    if ans is True: verify(s.get_model())
                    if ans is False:
                        pending.remove(n); s.add_clause([-tags[n]])
            if not pending: break
    print("inside",inside,"circular cut",cut,"slack",slack,
          "UNSAT",len(tags)-len(pending),"/",len(tags),
          "remaining (earlyX,earlyY,earlyZ,exterior Z)",[branches[n][:4] for n in pending],
          flush=True)
    return len(pending)

items=sorted(groups.items(),key=lambda g:(g[0][1] in range(1,31),-g[0][2],g[0]))
left=0
for k,(key,bs) in enumerate(items):
    stop=monotonic()+(start+246-monotonic())/(len(items)-k)
    left+=experiment(key,bs,stop)
print("remaining previously unresolved splits / nonwrap exception seats:",left,"/",len(todo))
```
