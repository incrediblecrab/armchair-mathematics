```python
from itertools import combinations
from functools import lru_cache
from time import monotonic
from collections import Counter
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Solver

# Change coordinates, not the family. X1..X15 and Y1..Y15 are the
# exclusive neighbors of A and B in clockwise order. Each internal cut
# gives four *ordered* wing chains of known sizes, before choosing either
# interleaving. This exposes all 30 exclusive contacts as unit clauses.
# Red/blue avoidance on fixed-order projections goes in immediately;
# copies depending on the interleavings are separated on actual K40 models.
start = monotonic()
deadline = start+249
A,B = 0,31
X,Y,E = list(range(1,16)),list(range(16,31)),list(range(32,40))
center = [B]+E+[A]
edges = list(combinations(range(40),2))
branches = [(9,1,3),(9,2,2),(10,1,3),(10,2,2),(11,1,3),(11,2,2),
            (12,1,3),(12,2,2),(12,3,1),(13,1,3),(13,2,2),(13,3,1),
            (14,2,2),(15,2,3),(15,3,1),(16,3,2),(16,4,0)]

def experiment(c,p,holes,stop):
    m=c-1
    early=[X[:p],Y[:m-p]]
    late=[X[p:],Y[m-p:]]
    pool,f = IDPool(),[]
    def v(*k): return pool.id(k)
    def x(i,j): return v("blue",min(i,j),max(i,j))
    def card(ls,k,lower=False):
        ls=list(ls)
        if (lower and k<=0) or (not lower and k>=len(ls)): return
        if k<0 or k>len(ls):
            f.append([])
            return
        op=CardEnc.atleast if lower else CardEnc.atmost
        f.extend(op(lits=ls,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses)
    def shared_or(key,ls):
        t=v(*key)
        f.append([-t]+ls)
        f.extend([[-j,t] for j in ls])
        return t

    f.append([x(A,B)])
    for i in X: f.extend([[x(A,i)],[-x(B,i)]])
    for i in Y: f.extend([[-x(A,i)],[x(B,i)]])
    for i in E: f.extend([[x(A,i)],[x(B,i)]])

    # o(i,j) for i in X, j in Y means i precedes j in J, before
    # taking the physical cut. Its rows/columns are Ferrers thresholds.
    def o(i,j): return v("clockwise X before Y",i,j)
    for k,i in enumerate(X):
        for h,j in enumerate(Y):
            t=o(i,j)
            if k<p and h>=m-p: f.append([t])
            if k>=p and h<m-p: f.append([-t])
            if k: f.append([-t,o(X[k-1],j)])
            if h<14: f.append([-t,o(i,Y[h+1])])
            f.append([-t,-x(i,j)])
    debt=[]
    slack=6-2*holes
    tags={}
    for i in X+Y+E:
        r=[-x(i,j) for j in range(40) if i!=j]
        card(r,14,True)
        if slack==0:
            card(r,14)
        else:
            with ITotalizer(lits=r,ubound=14+slack,top_id=pool.top) as t:
                f.extend(t.cnf.clauses)
                pool.top=t.top_id
                f.append([-t.rhs[14+slack]])
                debt.extend(t.rhs[14:14+slack])
                if i in E: tags[i]=t.rhs[14]
    card(debt,slack)
    hi=[]
    for i,j in combinations(E,2):
        t=v("chosen high edge",i,j)
        hi.append(t)
        f.append([-t,x(i,j)])
        if slack: f.extend([[-t,-tags[i]],[-t,-tags[j]]])
    f.append(hi)

    # Tight flank neighborhood rank constraints; layer names come
    # from the direction of traversal, not the physical red order.
    for z,order in ((A,X+[B]+E),(B,Y[::-1]+[A]+E[::-1])):
        lev=[[v("rank",z,j,r) for j in order] for r in range(3)]
        f.append([lev[0][15]])
        for i,j in enumerate(order):
            ls=[l[i] for l in lev]
            f.append(ls)
            for u,w in combinations(ls,2): f.append([-u,-w])
            if i>15: f.append([-ls[0]])
        for l in lev: card(l,9)
        for k in (3,6,9,12,15,20):
            for lo,up in combinations(range(3),2):
                card(lev[up][:k]+lev[lo][k:],9)
        for i,j in combinations(range(len(order)),2):
            for r in range(3):
                for s in range(r+1):
                    f.append([-lev[r][i],-lev[s][j],-x(order[i],order[j])])

    # In a source's clockwise neighborhood (or sink's reverse one)
    # the exterior contacts precede F,J,G. A contact, F, G occupies
    # all three levels. Its F-exclusive contacts fill level 3 together
    # with G; its G-exclusive contacts occupy levels 1,2.
    for z in E:
        flags=[]
        for rev in (False,True):
            side=[j for j in E if j!=z and ((j<z)==rev)]
            on=shared_or(("dir",z,rev),[x(z,j) for j in side])
            flags.append(on)
            Fside,Gside=(Y[::-1],X[::-1]) if rev else (X,Y)
            card([x(z,i) for i in Fside]+[on]*0,15)
            ft=[v("top",z,rev,i) for i in Fside]
            for t,i in zip(ft,Fside):
                f.extend([[-t,on],[-t,x(z,i)],[-on,-x(z,i),t]])
            card(ft,8)
            lo=[v("lo",z,rev,i) for i in Gside]
            md=[v("mid",z,rev,i) for i in Gside]
            for h,i in enumerate(Gside):
                f.extend([[-on,-x(z,i),lo[h],md[h]],[-lo[h],-md[h]]])
                for u in (lo[h],md[h]):
                    f.extend([[-u,on],[-u,x(z,i)]])
                for j in side: f.append([-lo[h],-x(z,j),-x(i,j)])
            card(lo+[x(z,j) for j in side],9)
            card(md,8)
            for i,j in combinations(range(15),2):
                e=x(Gside[i],Gside[j])
                f.extend([[-md[i],-lo[j],-e],[-md[i],-md[j],-e],
                          [-lo[i],-lo[j],-e],[-ft[i],-ft[j],-x(Fside[i],Fside[j])]])
        f.append([-flags[0],-flags[1]])

    # Six deterministic projections: all of X or all of Y with the
    # center, and one homogeneous chain from each physical wing.
    proj={tuple(l+center+e) for l in late for e in early}
    proj.update([tuple(late[t]+center+early[t]) for t in (0,1)])
    for idx,order in enumerate(sorted(proj)):
        n=len(order)
        for i,j,k in combinations(range(n),3):
            f.extend([[-x(order[i],order[j]),-x(order[j],order[k]),v("two",idx,i,k)],
                      [-v("two",idx,i,j),-v("two",idx,j,k),-x(order[i],order[k])]])
        for h in range(1,10):
            for i in range(n-h):
                for j in range(i+h,n):
                    for ori in (0,1):
                        head=[] if h==9 else [v("alt",idx,h,ori,i,j)]
                        if h<9 and j-i>h:
                            l,r=(i,j-1) if not ori else (i+1,j)
                            f.append([-v("alt",idx,h,ori,l,r)]+head)
                        cl=[x(order[i],order[j])]
                        if h>1:
                            l,r=(i+1,j) if not ori else (i,j-1)
                            cl.append(-v("alt",idx,h-1,1-ori,l,r))
                        f.append(cl+head)

    stats=Counter()
    with Solver(name="g4",bootstrap_with=f) as s:
        for iteration in range(500):
            if monotonic()>stop: break
            s.conf_budget(1800)
            ans=s.solve_limited()
            if ans is False: return "UNSAT",dict(stats)
            if ans is None:
                stats["limited calls"]+=1
                continue
            yes={i for i in s.get_model() if i>0}
            def merge(wings):
                xx,yy=wings
                return sorted(xx+yy,key=lambda i:
                    xx.index(i)+sum(o(i,j) not in yes for j in yy) if i in xx
                    else yy.index(i)+sum(o(j,i) in yes for j in xx))
            order=merge(late)+center+merge(early)
            rows=[sum(1<<j for j in range(40) if j!=i and x(order[i],order[j]) in yes)
                  for i in range(40)]
            def blue(i,j): return rows[i]>>j&1
            added=0
            def reject(pos,es,positive):
                nonlocal added
                q=[order[i] for i in pos]
                cl=[x(order[i],order[j])*(1 if positive else -1) for i,j in es]
                for i,j in zip(q,q[1:]):
                    if i in X and j in Y: cl.append(-o(i,j))
                    if i in Y and j in X: cl.append(o(j,i))
                # Mixed consecutive pairs crossing the cut would have
                # reversed clockwise order. With no center in the
                # subset, guard using the actual model's order literals.
                cl=cl[:len(es)]+[(-abs(t) if abs(t) in yes else abs(t)) for t in cl[len(es):]]
                s.add_clause(cl)
                added+=1

            @lru_cache(None)
            def path(i,j,h,ori):
                if j-i<h or blue(i,j): return ()
                if h==1: return (i,j) if not ori else (j,i)
                for k in range(i+1,j):
                    u=path(k,j,h-1,1) if not ori else path(i,k,h-1,0)
                    if u: return ((i,) if not ori else (j,))+u
                return ()
            for i,j in edges:
                for ori in (0,1):
                    q=path(i,j,9,ori)
                    if q: reject(sorted(q),list(zip(q,q[1:])),True)
            for q in combinations(range(40),5):
                if all(blue(q[h-1],q[h]) for h in range(5)):
                    reject(q,list(zip(q,q[1:]+q[:1])),False)
                    if added>=500: break
            stats["models"]+=1
            stats["separated clauses"]+=added
            if not added:
                @lru_cache(None)
                def count(i,j,h,ori):
                    if j-i<h or blue(i,j): return 0
                    if h==1: return 1
                    return sum(count(k,j,h-1,1) if not ori else count(i,k,h-1,0)
                               for k in range(i+1,j))
                I,R=[sum(count(i,j,9,u) for i,j in edges) for u in (0,1)]
                C=sum(all(blue(q[h-1],q[h]) for h in range(5))
                      for q in combinations(range(40),5))
                print("physical blue rows",rows,"exact (I,R,C)",(I,R,C),flush=True)
                assert (I,R,C)==(0,0,0)
                raise SystemExit
    return "UNKNOWN",dict(stats)

for k,(c,p,h) in enumerate(branches):
    stop=monotonic()+(deadline-monotonic())/(len(branches)-k)
    result,stats=experiment(c,p,h,stop)
    print("cut",c,"p",p,"nonflank deficit cap",6-2*h,result,stats,flush=True)
```
