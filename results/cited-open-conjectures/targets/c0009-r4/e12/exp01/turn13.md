```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Solver

# Next-largest gap: 29 seats, one degree-25 flank A and one degree-24
# flank B. Orient clockwise from the high flank, retaining EVERY cut.
# The two red-degree capacities 14+15 are exhausted inside the gap.
# X sees A only (15 seats), Y sees B only (14); all nine exterior
# vertices see both. Two of those nine form the other anchor edge.
start = monotonic()
A,B = 0,30
X,Y,E = list(range(1,16)),list(range(16,30)),list(range(31,40))
J = X+Y
center = [B]+E+[A]
edges = list(combinations(range(40),2))

def holes(az,bz,ared,bred):
    result = 0
    for d in (0,1):
        need = [[0,0],[0,0]]
        l,r = 0,39
        for h in range(8):
            row = (h+d)%2==0
            for z,k in enumerate((az,bz)):
                need[z][row] += (l<=k<r if row else l<k<=r)
            if row: r-=1
            else: l+=1
        result=max(result,sum(max(0,t-u) for ns,rs in zip(need,(ared,bred))
                              for t,u in zip(ns,rs)))
    return result

external = [holes(s,s+30,(0,14),(15,0)) for s in range(10)]
print("29-gap high/low flanks: nonwrapping minimum holes",external,flush=True)
assert min(external)>=4  # At least one anchor deficit; at most three holes.

branches = {}
for p in range(16):
    for y in range(15):
        # In physical order: late J, B,E,A, early J.
        q=14-y
        h=holes(39-p-y,29-p-y,(q,y),(15-p,p))
        if h<=3 and not (min(p,q+1)>=5 or min(p+1,q)>=5):
            branches[p,y]=7-2*h
print("internal (early X,early Y) splits after rectangle and holes:",
      len(branches),"by nonflank deficit cap",dict(Counter(branches.values())),flush=True)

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

# A shared solver for all cuts. e[i] means i is before the cut in J;
# o[i,j] gives the unknown clockwise merge of the two ordered chains.
e={i:v("early",i) for i in J}
o={(i,j):v("X before Y",i,j) for i in X for j in Y}
for chain in (X,Y):
    for i,j in zip(chain,chain[1:]): f.append([-e[j],e[i]])
for k,i in enumerate(X):
    for h,j in enumerate(Y):
        t=o[i,j]
        if k: f.append([-t,o[X[k-1],j]])
        if h+1<len(Y): f.append([-t,o[i,Y[h+1]]])
        f.extend([[-t,-x(i,j)],[-t,-e[j],e[i]],[t,-e[i],e[j]]])

debt=[]
threshold={}
for i in J+E:
    red=[-x(i,j) for j in range(40) if i!=j]
    card(red,14,True)
    with ITotalizer(lits=red,ubound=21,top_id=pool.top) as t:
        f.extend(t.cnf.clauses)
        pool.top=t.top_id
        f.append([-t.rhs[21]])
        debt.extend(t.rhs[14:21])
        threshold[i]=t.rhs[14],t.rhs[15]
with ITotalizer(lits=debt,ubound=7,top_id=pool.top) as t:
    f.extend(t.cnf.clauses)
    pool.top=t.top_id
    cap=list(t.rhs)
    f.append([-cap[7]])
tags=[]
for i,j in permutations(E,2):
    t=v("high,at least 24",i,j)
    tags.append(t)
    f.extend([[-t,x(i,j)],[-t,-threshold[i][0]],[-t,-threshold[j][1]]])
f.append(tags)

for z,order in ((A,X+[B]+E),(B,Y[::-1]+[A]+E[::-1])):
    flank=B if z==A else A
    lev=[[v("flank level",z,i,r) for i in order] for r in range(3)]
    for k,i in enumerate(order):
        ls=[l[k] for l in lev]
        f.append(ls)
        for u,w in combinations(ls,2): f.append([-u,-w])
        if i==flank: f.append([ls[0]])
        if i in E: f.append([-ls[0]])
    for ls in lev: card(ls,9)
    for k in (3,6,9,12,15,19):
        for lo,up in combinations(range(3),2):
            card(lev[up][:k]+lev[lo][k:],9)
    for k,h in combinations(range(len(order)),2):
        for r in range(3):
            for s in range(r+1):
                f.append([-lev[r][k],-lev[s][h],-x(order[k],order[h])])

for z in E:
    dirs=[]
    for rev in (False,True):
        side=[j for j in E if j!=z and ((j<z)==rev)]
        on=v("direction",z,rev)
        dirs.append(on)
        f.append([-on]+[x(z,j) for j in side])
        for j in side: f.append([-x(z,j),on])
        Fs,Gs=(Y[::-1],X[::-1]) if rev else (X,Y)
        ft=[v("third",z,rev,i) for i in Fs]
        lo=[v("first",z,rev,i) for i in Gs]
        md=[v("second",z,rev,i) for i in Gs]
        for i,t in zip(Fs,ft):
            f.extend([[-t,on],[-t,x(z,i)],[-on,-x(z,i),t]])
        for i,l,m in zip(Gs,lo,md):
            f.extend([[-on,-x(z,i),l,m],[-l,-m]])
            for t in (l,m): f.extend([[-t,on],[-t,x(z,i)]])
            for j in side: f.append([-l,-x(z,j),-x(i,j)])
        card(ft,8)
        card(md,8)
        card(lo+[x(z,j) for j in side],9)
        for i,j in combinations(range(len(Fs)),2):
            f.append([-ft[i],-ft[j],-x(Fs[i],Fs[j])])
        for i,j in combinations(range(len(Gs)),2):
            u=x(Gs[i],Gs[j])
            f.extend([[-lo[i],-lo[j],-u],[-md[i],-lo[j],-u],[-md[i],-md[j],-u]])
    f.append([-dirs[0],-dirs[1]])

# Exact blue perimeters in the variable cyclic order center,J. For
# each feasible ordered triple record a forward two-edge path. Two
# such consecutive paths plus their extreme edge are exactly a C5.
def before(i,j):
    if i in X and j in Y: return o[i,j]
    if i in Y and j in X: return -o[j,i]
    if i in center:
        return j not in center or center.index(i)<center.index(j)
    if j in center: return False
    return i<j
for ss in combinations(range(40),3):
    for i,j,k in permutations(ss):
        g=[before(i,j),before(j,k)]
        if any(t is False for t in g): continue
        guard=[-t for t in g if t is not True]
        f.append(guard+[-x(i,j),-x(j,k),v("two",i,k)])
        f.append(guard+[-v("two",i,j),-v("two",j,k),-x(i,k)])

# Four fixed supersequences contain late U,center,early V for U,V
# independently X or Y. Activate only the physical seats. Inactive
# seats cannot support a red edge; duplicate occurrences are never
# simultaneously active. This encodes both red orientations on all
# four projections without rebuilding the CNF at each cut.
for z,(U,V) in enumerate(((X,X),(X,Y),(Y,X),(Y,Y))):
    order=U+center+V
    active=[-e[i] for i in U]+[None]*len(center)+[e[i] for i in V]
    n=len(order)
    for h in range(1,10):
        for i in range(n-h):
            for j in range(i+h,n):
                for ori in (0,1):
                    head=[] if h==9 else [v("alt",z,h,ori,i,j)]
                    if h<9 and j-i>h:
                        l,r=(i,j-1) if not ori else (i+1,j)
                        f.append([-v("alt",z,h,ori,l,r)]+head)
                    if order[i]==order[j]: continue
                    cl=[x(order[i],order[j])]+[-a for a in (active[i],active[j]) if a is not None]
                    if h>1:
                        l,r=(i+1,j) if not ori else (i,j-1)
                        cl.append(-v("alt",z,h-1,1-ori,l,r))
                    f.append(cl+head)

def fix(chain,k):
    return ([e[chain[k-1]]] if k else [])+([-e[chain[k]]] if k<len(chain) else [])

def inspect(s,ass,p,y):
    yes={i for i in s.get_model() if i>0}
    merge=sorted(J,key=lambda i:
                 X.index(i)+sum(o[i,j] not in yes for j in Y) if i in X else
                 Y.index(i)+sum(o[j,i] in yes for j in X))
    order=merge[p+y:]+center+merge[:p+y]
    assert all((e[i] in yes)==(k<p+y) for k,i in enumerate(merge))
    rows=[sum(1<<j for j in range(40) if j!=i and x(order[i],order[j]) in yes)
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
    count=0
    for i,j in edges:
        for r in (0,1):
            q=path(i,j,9,r)
            if not q: continue
            physical=[order[k] for k in sorted(q)]
            guards=[]
            for a,b in zip(physical,physical[1:]):
                if (a in X and b in Y) or (a in Y and b in X):
                    t=abs(before(a,b))
                    guards.append(-t if t in yes else t)
            s.add_clause([-t for t in ass]+guards+
                         [x(order[k],order[h]) for k,h in zip(q,q[1:])])
            count+=1
    if count: return count
    @lru_cache(None)
    def paths(i,j,h,r):
        if j-i<h or blue(i,j): return 0
        if h==1: return 1
        return sum(paths(i,k,h-1,0) if r else paths(k,j,h-1,1)
                   for k in range(i+1,j))
    I,R=[sum(paths(i,j,9,r) for i,j in edges) for r in (0,1)]
    C=sum(all(blue(q[h-1],q[h]) for h in range(5)) for q in combinations(range(40),5))
    print("physical blue rows",rows,"independent (I,R,C)",(I,R,C),flush=True)
    assert (I,R,C)==(0,0,0)
    raise SystemExit

pending=set(branches)
hist=Counter()
print("shared CNF variables / clauses:",pool.top,len(f),flush=True)
with Solver(name="g4",bootstrap_with=f) as s:
    for budget in (200,700,2200,7000,20000):
        for p,y in sorted(pending,key=lambda t:(branches[t],sum(t),t)):
            if monotonic()-start>247: break
            ass=fix(X,p)+fix(Y,y)+[-cap[branches[p,y]]]
            for _ in range(8):
                if monotonic()-start>247: break
                s.conf_budget(budget)
                ans=s.solve_limited(assumptions=ass)
                if ans is False:
                    pending.remove((p,y))
                    break
                if ans is None: break
                hist["models"]+=1
                hist["red clauses"]+=inspect(s,ass,p,y)
        print("budget",budget,"UNSAT",len(branches)-len(pending),"/",len(branches),
              "separation",dict(hist),flush=True)
        if not pending or monotonic()-start>247: break
print("unresolved (early X,early Y,nonflank deficit cap):",
      [(p,y,branches[p,y]) for p,y in sorted(pending)])
```
