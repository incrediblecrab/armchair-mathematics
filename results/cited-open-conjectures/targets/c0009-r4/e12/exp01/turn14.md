```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from time import monotonic
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Solver

# A 29-seat gap with TWO degree-24 flanks has exactly one spare
# missed contact: either an interior vertex misses both flanks, or
# an exterior vertex misses one. In the latter case name that flank A
# by reflection. Test cuts in the gap; the exceptional vertex's order
# relative to both chains is free, not silently fixed by its label.
start = monotonic()
def run(internal,stop):
    A,B,Z=0,30,39
    nx,ny=(14,14) if internal else (15,14)
    X=list(range(1,nx+1))
    Y=list(range(nx+1,nx+ny+1))
    E=list(range(31,39)) if not internal else list(range(31,40))
    if internal: Z=29
    J=X+Y+([Z] if internal else [])
    ext=E+([] if internal else [Z])
    center=[B]+E+[A]
    assert sorted(J+ext+[A,B])==list(range(40))
    pool,f=IDPool(),[]
    def v(*k): return pool.id(k)
    def x(i,j): return v("blue",min(i,j),max(i,j))
    def card(ls,k,lower=False):
        ls=list(ls)
        if (lower and k<=0) or (not lower and k>=len(ls)): return
        if (lower and k>len(ls)) or (not lower and k<0):
            f.append([])
            return
        op=CardEnc.atleast if lower else CardEnc.atmost
        f.extend(op(lits=ls,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses)

    f.append([x(A,B)])
    for i in X: f.extend([[x(A,i)],[-x(B,i)]])
    for i in Y: f.extend([[-x(A,i)],[x(B,i)]])
    for i in E: f.extend([[x(A,i)],[x(B,i)]])
    f.extend([[-x(A,Z)],[-x(B,Z)] if internal else [x(B,Z)]])

    # Fixed circular cut at B for blue only: B, exterior, A, gap.
    # Within either variable block, enforce a strict total order by
    # transitivity. Constants simplify the chain/preorder clauses.
    block={B:0,A:2,**{i:1 for i in ext},**{i:3 for i in J}}
    chain={i:k for k,ls in enumerate((X,Y,E,[A],[B],[Z])) for i in ls}
    def before(i,j):
        if block[i]!=block[j]: return block[i]<block[j]
        if chain[i]==chain[j]: return i<j
        t=v("order",min(i,j),max(i,j))
        return t if i<j else -t
    def neg(t): return not t if type(t) is bool else -t
    def emit(ls):
        if not any(t is True for t in ls):
            f.append([t for t in ls if t is not False])
    early={i:v("early",i) for i in J}
    for i,j in permutations(J,2):
        emit([neg(before(i,j)),-early[j],early[i]])
    for i in X:
        for j in Y: emit([neg(before(i,j)),-x(i,j)])
    for u,w,t in combinations(range(40),3):
        for i,j,k in permutations((u,w,t)):
            a,b=before(i,j),before(j,k)
            if a is False or b is False: continue
            g=[neg(h) for h in (a,b) if h is not True]
            emit(g+[before(i,k)])
            f.extend([g+[-x(i,j),-x(j,k),v("two",i,k)],
                      g+[-v("two",i,j),-v("two",j,k),-x(i,k)]])

    debt=[]; high={}
    for i in J+ext:
        red=[-x(i,j) for j in range(40) if i!=j]
        card(red,14,True)
        with ITotalizer(lits=red,ubound=20,top_id=pool.top) as t:
            f.extend(t.cnf.clauses); pool.top=t.top_id
            f.append([-t.rhs[20]]); debt.extend(t.rhs[14:20])
            if i in E: high[i]=-t.rhs[14]
    with ITotalizer(lits=debt,ubound=6,top_id=pool.top) as t:
        f.extend(t.cnf.clauses); pool.top=t.top_id
        cap=list(t.rhs); f.append([-cap[6]])
    hp=[]
    for i,j in combinations(E,2):
        h=v("two high anchors",i,j); hp.append(h)
        f.extend([[-h,x(i,j)],[-h,high[i]],[-h,high[j]]])
    f.append(hp)

    # Rank constraints on the two known exclusive chains and the common
    # exterior. Ignoring Z in these projections only weakens them.
    for z,order in ((A,X+[B]+E),(B,Y[::-1]+[A]+E[::-1])):
        lev=[[v("level",z,i,r) for i in order] for r in range(3)]
        for k,i in enumerate(order):
            ls=[l[k] for l in lev]; f.append(ls)
            for u,w in combinations(ls,2): f.append([-u,-w])
            if i in (A,B): f.append([ls[0]])
            if i in E: f.append([-ls[0]])
        for ls in lev: card(ls,9)
        for k in (3,6,9,12,15,19):
            for lo,up in combinations(range(3),2):
                card(lev[up][:k]+lev[lo][k:],9)
        for i,j in combinations(range(len(order)),2):
            for r in range(3):
                for s in range(r+1):
                    f.append([-lev[r][i],-lev[s][j],-x(order[i],order[j])])
    for z in E:
        flags=[]
        for rev in (False,True):
            side=[j for j in E if j!=z and ((j<z)==rev)]
            on=v("direction",z,rev); flags.append(on)
            f.append([-on]+[x(z,j) for j in side])
            for j in side: f.append([-x(z,j),on])
            F,G=(Y[::-1],X[::-1]) if rev else (X,Y)
            top=[v("top",z,rev,i) for i in F]
            lo=[v("lo",z,rev,i) for i in G]
            mid=[v("mid",z,rev,i) for i in G]
            for i,t in zip(F,top):
                f.extend([[-t,on],[-t,x(z,i)],[-on,-x(z,i),t]])
            for i,l,m in zip(G,lo,mid):
                f.extend([[-on,-x(z,i),l,m],[-l,-m]])
                for t in (l,m): f.extend([[-t,on],[-t,x(z,i)]])
                for j in side: f.append([-l,-x(z,j),-x(i,j)])
            card(top,8); card(mid,8); card(lo+[x(z,j) for j in side],9)
            for i,j in combinations(range(len(F)),2):
                f.append([-top[i],-top[j],-x(F[i],F[j])])
            for i,j in combinations(range(len(G)),2):
                u=x(G[i],G[j])
                f.extend([[-lo[i],-lo[j],-u],[-mid[i],-lo[j],-u],[-mid[i],-mid[j],-u]])
        f.append([-flags[0],-flags[1]])

    for z,(U,V) in enumerate(((X,X),(X,Y),(Y,X),(Y,Y))):
        order=U+center+V
        active=[-early[i] for i in U]+[None]*len(center)+[early[i] for i in V]
        n=len(order)
        for h in range(1,10):
            for i in range(n-h):
                for j in range(i+h,n):
                    for r in (0,1):
                        head=[] if h==9 else [v("alt",z,h,r,i,j)]
                        if h<9 and j-i>h:
                            l,k=(i,j-1) if not r else (i+1,j)
                            f.append([-v("alt",z,h,r,l,k)]+head)
                        if order[i]==order[j]: continue
                        cl=[x(order[i],order[j])]+[-a for a in (active[i],active[j]) if a is not None]
                        if h>1:
                            l,k=(i+1,j) if not r else (i,j-1)
                            cl.append(-v("alt",z,h-1,1-r,l,k))
                        f.append(cl+head)

    branches={}
    for p in range(nx+1):
        for y in range(ny+1):
            for ez in range(2 if internal else 1):
                if internal and (p,y,ez)>(ny-y,nx-p,1-ez): continue
                q=ny-y
                if min(p,q+1)>=5 or min(p+1,q)>=5: continue
                m=p+y+ez
                # Z inside: it is red to both flanks, on its own wing.
                # Z outside: it is red to A only and precedes A.
                rl=((q+1-ez,y+ez),(nx-p+int(internal)-ez,p+ez))
                hmin=0
                for d in (0,1):
                    slots=[[0,0],[0,0]]; l,t=0,39
                    for h in range(8):
                        row=(h+d)%2==0
                        for z,pos in enumerate((39-m,29-m)):
                            slots[z][row]+=l<=pos<t if row else l<pos<=t
                        if row: t-=1
                        else: l+=1
                    hmin=max(hmin,sum(max(0,a-b) for ns,rs in zip(slots,rl)
                                      for a,b in zip(ns,rs)))
                if hmin<=3: branches[p,y,ez]=6-2*hmin

    def fix(chain,k):
        return ([early[chain[k-1]]] if k else [])+([-early[chain[k]]] if k<len(chain) else [])
    def inspect(s,ass):
        yes={i for i in s.get_model() if i>0}
        def holds(t): return t if type(t) is bool else (abs(t) in yes)==(t>0)
        base=sorted(range(40),key=lambda j:sum(holds(before(i,j)) for i in range(40) if i!=j))
        assert all(holds(before(i,j)) for i,j in combinations(base,2))
        cut=len(center)+int(not internal)+sum(early[i] in yes for i in J)
        order=base[cut:]+base[:cut]
        rows=[sum(1<<j for j in range(40) if i!=j and x(order[i],order[j]) in yes)
              for i in range(40)]
        def blue(i,j): return rows[i]>>j&1
        @lru_cache(None)
        def path(i,j,h,r):
            if j-i<h or blue(i,j): return ()
            if h==1: return (j,i) if r else (i,j)
            for k in range(i+1,j):
                q=path(i,k,h-1,0) if r else path(k,j,h-1,1)
                if q: return ((j,) if r else (i,))+q
            return ()
        added=0
        for i,j in combinations(range(40),2):
            for r in (0,1):
                q=path(i,j,9,r)
                if not q: continue
                sub=[order[k] for k in sorted(q)]
                guards=[]
                for a,b in zip(sub,sub[1:]):
                    t=before(a,b)
                    if type(t) is not bool: guards.append(-t if holds(t) else t)
                s.add_clause([-t for t in ass]+guards+
                             [x(order[k],order[l]) for k,l in zip(q,q[1:])])
                added+=1
        if added: return added
        @lru_cache(None)
        def count(i,j,h,r):
            if j-i<h or blue(i,j): return 0
            if h==1: return 1
            return sum(count(i,k,h-1,0) if r else count(k,j,h-1,1) for k in range(i+1,j))
        I,R=[sum(count(i,j,9,r) for i,j in combinations(range(40),2)) for r in (0,1)]
        C=sum(all(blue(q[h-1],q[h]) for h in range(5)) for q in combinations(range(40),5))
        print("physical blue rows",rows,"independent (I,R,C)",(I,R,C),flush=True)
        assert (I,R,C)==(0,0,0)
        raise SystemExit

    pending=set(branches); stats=Counter()
    print("exception",("inside" if internal else "outside"),"internal-cut branches",
          len(pending),"by deficit cap",dict(Counter(branches.values())),flush=True)
    with Solver(name="g4",bootstrap_with=f) as s:
        for budget in (180,650,2200,8000,24000):
            for p,y,ez in sorted(pending,key=lambda t:(branches[t],sum(t),t)):
                if monotonic()>stop: break
                ass=fix(X,p)+fix(Y,y)+[-cap[branches[p,y,ez]]]
                if internal: ass.append(early[Z] if ez else -early[Z])
                for _ in range(8):
                    if monotonic()>stop: break
                    s.conf_budget(budget); ans=s.solve_limited(assumptions=ass)
                    if ans is False:
                        pending.remove((p,y,ez)); break
                    if ans is None: break
                    stats["models"]+=1; stats["red clauses"]+=inspect(s,ass)
            print("budget",budget,"UNSAT",len(branches)-len(pending),"/",len(branches),
                  dict(stats),flush=True)
            if not pending or monotonic()>stop: break
    print("remaining early X,Y,Z and cap:",[(t,branches[t]) for t in sorted(pending)],flush=True)

run(True,start+125)
run(False,start+250)
```
