```python
from itertools import combinations
from functools import cache
from random import Random
from time import monotonic
from pysat.solvers import Solver
from pysat.card import ITotalizer, CardEnc, EncType

start = monotonic()
rng = Random(740718)
V = range(40)
E = list(combinations(V,2))
T = [[0]*40 for _ in V]
for t,(i,j) in enumerate(E,1):
    T[i][j] = T[j][i] = t
L = (0,6,0,6,0,6,0,0)
U = (7,7,1,7,1,7,1,7)
Q = (0,2,4,6,7,32,33,35,37,39)

def seed(i,j):
    a,r = divmod(i,8)
    b,s = divmod(j,8)
    if a==b: return False
    if (a,b)==(0,1): return L[r]<=s
    if (a,b) in ((1,2),(2,3)): return r<s
    if (a,b)==(3,4): return r<=U[s]
    if (a,b)==(0,4): return L[r]+2>U[s]
    return True

B = {T[i][j] for i,j in E if seed(i,j)}
red = set(range(1,781))-B
middle = {T[i][j] for i,j in combinations(range(8,32),2)}
assert len(B)==507 and len(B&middle)==120
assert all(T[39-i][39-j] in B for i,j in E if T[i][j] in B)
o = list(range(1,40))+[0]
F = [[T[u][v] for v in o] for u in o]

S = Solver(name='cadical195')
cl = S.add_clause
top = 780
def new():
    global top
    top += 1
    return top

def thresholds(xs,k):
    global top
    xs = list(xs)
    if not xs: return []
    if len(xs)==1: return xs
    with ITotalizer(lits=xs,ubound=min(k,len(xs)-1),top_id=top) as z:
        top = z.top_id
        S.append_formula(z.cnf.clauses)
        return list(z.rhs)

def bound(xs,k):
    if len(xs)>k: cl([-thresholds(xs,k)[k]])

adds = thresholds(sorted(red),18)
cl([-adds[18]])
bound([-t for t in sorted(B)],29)
am = thresholds(sorted(red&middle),12)
ao = thresholds(sorted(red-middle),18)
dm = thresholds([-t for t in sorted(B&middle)],12)
# These two exclusions at cap 18 were certified in turn 6.
cl(sorted(red&middle))
cl([-am[11]])
# D_middle <= A_middle. Because forward totalizer outputs need not
# be tight, impose the link only inside a box via negative assumptions.
cl([T[i][j] for i,j in combinations(Q,2)])

two = {(i,j):new() for i,j in E if j-i>=2}
for i,h,j in combinations(V,3):
    cl([-T[i][h],-T[h][j],two[i,j]])
    if h-i>=2 and j-h>=2:
        cl([-two[i,h],-two[h,j],-T[i][j]])
for i,j,h,k,l in combinations(V,5):
    cyc = (T[i][j],T[j][h],T[h][k],T[k][l],T[i][l])
    nr = sum(t in red for t in cyc)
    assert nr
    if nr==1: cl([-t for t in cyc])

X,Y = {},{}
for d in range(1,40):
    for i in range(40-d):
        j=i+d
        e=F[i][j]
        for k in range(2,min(9,d+1)+1):
            x=X[i,j,k]=new()
            y=Y[i,j,k]=new()
            if d>=k:
                cl([-X[i,j-1,k],x]); cl([-Y[i+1,j,k],y])
            if k==2:
                cl([e,x]); cl([e,y])
            else:
                cl([e,-Y[i+1,j,k-1],x]); cl([e,-X[i,j-1,k-1],y])
        if d>=9:
            cl([e,-Y[i+1,j,9]]); cl([e,-X[i,j-1,9]])

# A clockwise blue neighborhood has three increasing-path levels,
# each a red clique of size <=9, so no degree can exceed 27.
for v in V:
    bound([T[v][u] for u in V if u!=v],27)

@cache
def tails(i,j,k,s,budget):
    budget-=int(F[i][j] in B)
    if budget<0: return 0
    if k==2: return 1
    if s==0:
        return sum(tails(h,j,k-1,1,budget) for h in range(i+1,j-k+3))
    return sum(tails(i,h,k-1,0,budget) for h in range(i+k-2,j))
@cache
def opts(i,j,k,s,budget):
    budget-=int(F[i][j] in B)
    states=(((h,j,k-1,1,budget) for h in range(i+1,j-k+3)) if s==0 else
            ((i,h,k-1,0,budget) for h in range(i+k-2,j)))
    return tuple((st,tails(*st)) for st in states if tails(*st))
def emit(st,p):
    i,j,k,_,_=st
    p=p+(F[i][j],)
    if k==2:
        cl(list(p))
    else:
        for ch,_ in opts(*st): emit(ch,p)
def sample(st):
    p=[]
    while True:
        i,j,k,_,_=st
        p.append(F[i][j])
        if k==2: return tuple(sorted(p))
        u=rng.randrange(tails(*st))
        for ch,w in opts(*st):
            if u<w:
                st=ch
                break
            u-=w
roots=[(i,j,10,s) for i in range(31) for j in range(i+9,40) for s in (0,1)]
assert sum(tails(*r,0) for r in roots)==223
for r in roots:
    if tails(*r,0): emit((*r,0),())
    st=(*r,1)
    w=tails(*st)
    if 0<w<=150:
        emit(st,())
    elif w>150:
        for p in {sample(st) for _ in range(180)}: cl(list(p))

def cert(blue):
    b={(i,j) for i,j in E if F[i][j] in blue}
    @cache
    def walk(lo,hi,last,k,low):
        if k==0: return 1
        if hi-lo+1<k: return 0
        if low:
            return sum(walk(x+1,hi,x,k-1,False) for x in range(lo,hi-k+2)
                       if last==-1 or (x,last) not in b)
        return sum(walk(lo,x-1,x,k-1,True) for x in range(lo+k-1,hi+1)
                   if last==-1 or (last,x) not in b)
    C=sum((i,j) in b and (j,k) in b and (k,h) in b and (h,l) in b and (i,l) in b
          for i,j,k,h,l in combinations(V,5))
    return (walk(0,39,-1,10,True),walk(0,39,-1,10,False),C),sorted(b)
assert cert(B)[0]==(207,16,0)
def success():
    blue={v for v in S.get_model() if 1<=v<=780}
    a,d=len(blue-B),len(B-blue)
    counts,edges=cert(blue)
    assert counts==(0,0,0) and a<=18 and d<=a+11
    print("CERTIFIED COUNTEREXAMPLE cut,A,D,(I,R,C)",1,a,d,counts,
          "RELABELED BLUE EDGES",edges,flush=True)

S.set_phases([t if t in B else -t for t in range(1,781)])
print("cut 1 and mirror 39; setup variables, clauses, seconds:",
      top,S.nof_clauses(),round(monotonic()-start,1),flush=True)

# Core boosting: if H implies OR(C) for a subset of the outstanding
# unit costs, charge one mandatory addition and replace C by its unary
# thresholds 2,3,... . For every coloring, auxiliary variables can be
# chosen tight; its original cost then equals charged + residual cost.
res = set(red)
charged = 0
global_dead = False
found = False
sizes = []
checks = 0
while monotonic()-start<135 and not global_dead and not found:
    ass = [-t for t in sorted(res)]
    rng.shuffle(ass)
    S.conf_budget(18000)
    ans = S.solve_limited(assumptions=ass)
    checks+=1
    if ans is True:
        success(); found=True; break
    if ans is None:
        continue
    core = list(S.get_core() or [])
    assert set(core)<=set(ass)
    if not core:
        global_dead=True; break
    # Keep only verified UNSAT shrink steps. An inconclusive or SAT
    # shrinking probe makes no change to the core.
    for width in (max(1,len(core)//3),max(1,len(core)//6),1):
        ix=0
        while ix<len(core) and monotonic()-start<134:
            sub=core[:ix]+core[ix+width:]
            S.conf_budget(70)
            a=S.solve_limited(assumptions=sub)
            if a is False:
                core=list(S.get_core() or [])
                if not core: break
            elif a is True:
                success(); found=True; break
            else:
                ix+=width
        if not core or found: break
    if found: break
    if not core:
        global_dead=True; break
    costs=[-t for t in core]
    assert set(costs)<=res
    cl(costs)
    res.difference_update(costs)
    cap=18-charged
    if len(costs)>1:
        th=thresholds(costs,cap)
        if len(th)>cap: cl([-th[cap]])
        res.update(th[1:cap])
    charged+=1
    sizes.append(len(costs))
    print("mandatory units",charged,"core size",len(costs),
          "remaining budget",18-charged,"seconds",round(monotonic()-start,1),flush=True)
    if charged==19:
        global_dead=True; break
    if charged>=5:
        bound(sorted(res),18-charged)

# Retain the boosted formula and direct remaining time to exact middle
# counts, with cap 18 tried first. A box includes every coloring with
# exactly m middle additions and total cost <=k, even if it includes
# colorings with fewer than m middle additions as well.
proved=[18,14,13,13,13,13,13,13,14,15,16,17]+[18]*7
if not found and not global_dead:
    bound(sorted(res),18-charged)
roundno=0
while monotonic()-start<275 and not found and not global_dead:
    if min(proved)==18:
        global_dead=True; break
    jobs=[(None,18)]
    for m in (11,1,10,2,9,3,8,4,7,5,6):
        if proved[m]==18: continue
        jobs.append((m,18 if roundno%3!=1 else proved[m]+1))
    for m,k in jobs:
        if monotonic()-start>=275: break
        ass=[] if m is None else [-am[m],-ao[k-m],-dm[m],-adds[k]]
        S.conf_budget(min(13000,1300*(1+roundno//2)))
        ans=S.solve_limited(assumptions=ass)
        if ans is True:
            success(); found=True; break
        if ans is None: continue
        core=set(S.get_core() or [])
        assert core<=set(ass)
        cl([-t for t in core])
        if not core:
            global_dead=True; break
        for j in range(1,12):
            if (-am[m] in core or -dm[m] in core) and j>m: continue
            hi=18
            if -ao[k-m] in core: hi=min(hi,j+k-m)
            if -adds[k] in core: hi=min(hi,k)
            proved[j]=max(proved[j],hi)
        print("UNSAT box m,k",m,k,"excluded caps",proved[:12],
              "seconds",round(monotonic()-start,1),flush=True)
    roundno+=1
if global_dead: proved=[18]*19
print("RESULT: cuts 1/39 fully excluded",global_dead,"counterexample",found,
      "mandatory cost cores",sizes,"exact-m excluded caps",proved,flush=True)
S.delete()
```
