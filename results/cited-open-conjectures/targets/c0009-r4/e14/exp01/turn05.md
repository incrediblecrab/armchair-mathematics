```python
from itertools import combinations
from functools import cache
from random import Random
from time import monotonic
from pysat.solvers import Solver
from pysat.card import ITotalizer

start = monotonic()
rng = Random(501407)
n = 40
V = range(n)
E = list(combinations(V,2))
T = [[0]*n for _ in V]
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
assert len(B)==507 and {T[39-i][39-j] for i,j in E if T[i][j] in B}==B
cut = 1
o = [(cut+i)%40 for i in V]
F = [[T[u][v] for v in o] for u in o]

S = Solver(name='cadical195')
cl = S.add_clause
top = 780
def new():
    global top
    top += 1
    return top

# Forward totalizers: rhs[k] is forced by k+1 true inputs. Negative
# output assumptions impose upper bounds; no reverse implication is used.
ca = ITotalizer(lits=sorted(red),ubound=18,top_id=top)
top = ca.top_id
cd = ITotalizer(lits=[-t for t in sorted(B)],ubound=29,top_id=top)
top = cd.top_id
S.append_formula(ca.cnf.clauses)
S.append_formula(cd.cnf.clauses)

two = {(i,j):new() for i,j in E if j-i>=2}
for i,h,j in combinations(V,3):
    cl([-T[i][h],-T[h][j],two[i,j]])
    if h-i>=2 and j-h>=2: cl([-T[i][j],-two[i,h],-two[h,j]])
single = 0
for i,j,h,k,l in combinations(V,5):
    cyc = (T[i][j],T[j][h],T[h][k],T[k][l],T[i][l])
    nr=sum(t in red for t in cyc)
    assert nr
    if nr==1:
        cl([-t for t in cyc])
        single+=1

# Only the unresolved nonoriginal cut and its mirror matter here.
# X fixes the left vertex, Y the right; the opposite extremum can
# be anywhere inside the interval. These implications forbid ALL
# red paths, including ones involving multiple blue deletions.
X,Y = {},{}
for d in range(1,40):
    for i in range(40-d):
        j=i+d
        e=F[i][j]
        for k in range(2,min(9,d+1)+1):
            x=X[i,j,k]=new()
            y=Y[i,j,k]=new()
            if d>=k:
                cl([-X[i,j-1,k],x])
                cl([-Y[i+1,j,k],y])
            if k==2:
                cl([e,x]); cl([e,y])
            else:
                cl([e,-Y[i+1,j,k-1],x])
                cl([e,-X[i,j-1,k-1],y])
        if d>=9:
            cl([e,-Y[i+1,j,9]])
            cl([e,-X[i,j-1,9]])

# Materialize red paths with exactly one seed-blue edge e: deleting
# e demands an addition on each corresponding eight-edge support.
# Count all supports by endpoint DP and sample uniformly if numerous.
def weighted_draw(options):
    s=sum(v for _,v in options)
    p=rng.randrange(s)
    for x,v in options:
        if p<v: return x
        p-=v
    raise AssertionError
def paths_after_deleting(e,limit):
    @cache
    def opts(i,j,k,bside,need):
        if k==2: return ()
        if bside==0:
            it=((h,j,k-1,1,need-int(F[i][j]==e)) for h in range(i+1,j-k+3))
        else:
            it=((i,h,k-1,0,need-int(F[i][j]==e)) for h in range(i+k-2,j))
        return tuple((state,count(*state)) for state in it if count(*state))
    @cache
    def count(i,j,k,bside,need):
        t=F[i][j]
        if t in B and t!=e or need<int(t==e): return 0
        if k==2: return int(need==int(t==e))
        return sum(v for _,v in opts(i,j,k,bside,need))
    roots=[]
    for i in range(31):
        for j in range(i+9,40):
            for side in (0,1):
                state=(i,j,10,side,int(bool(e)))
                v=count(*state)
                if v: roots.append((state,v))
    total=sum(v for _,v in roots)
    def visit(st,p):
        i,j,k,side,need=st
        pp=p+(F[i][j],)
        if k==2:
            cl(list(pp))
        else:
            for child,_ in opts(*st): visit(child,pp)
    if total<=limit:
        for st,_ in roots: visit(st,())
        kept=total
    else:
        samples=set()
        for _ in range(limit):
            st=weighted_draw(roots)
            p=[]
            while True:
                i,j,k,side,need=st
                p.append(F[i][j])
                if k==2: break
                st=weighted_draw(opts(*st))
            samples.add(tuple(sorted(p)))
        for p in samples: cl(list(p))
        kept=len(samples)
    opts.cache_clear()
    count.cache_clear()
    return total,kept

# Compute the one-defect counts with a single common enumeration
# instead of building 507 independent DP tables.
@cache
def tails(i,j,k,side,budget):
    t=F[i][j]
    budget-=int(t in B)
    if budget<0: return 0
    if k==2: return 1
    if side==0:
        return sum(tails(h,j,k-1,1,budget) for h in range(i+1,j-k+3))
    return sum(tails(i,h,k-1,0,budget) for h in range(i+k-2,j))
def children(i,j,k,side,budget):
    budget-=int(F[i][j] in B)
    if side==0:
        return ((h,j,k-1,1,budget) for h in range(i+1,j-k+3))
    return ((i,h,k-1,0,budget) for h in range(i+k-2,j))
roots=[(i,j,10,side,1) for i in range(31) for j in range(i+9,40) for side in (0,1)]
npaths=sum(tails(*s) for s in roots)
zero=sum(tails(i,j,k,d,0) for i,j,k,d,_ in roots)
assert zero==223
if npaths<=500000:
    retained={t:[] for t in B}
    freq={t:0 for t in B}
    def dfs(s,p,defect):
        i,j,k,d,lim=s
        t=F[i][j]
        if t in B: defect=t
        p=p+(t,)
        if k==2:
            if not defect:
                cl(list(p))
            else:
                freq[defect]+=1
                row=retained[defect]
                if len(row)<100: row.append(p)
                else:
                    at=rng.randrange(freq[defect])
                    if at<100: row[at]=p
        else:
            for st in children(*s):
                if tails(*st): dfs(st,p,defect)
    for s in roots:
        if tails(*s): dfs(s,(),0)
    assert sum(freq.values())==npaths-zero
    for row in retained.values():
        for p in row: cl(list(p))
    print("one-deletion nonempty fibers, retained clauses:",
          sum(bool(v) for v in freq.values()),sum(map(len,retained.values())),flush=True)
else:
    paths_after_deleting(0,1000)
    weighted=[(s,tails(*s)) for s in roots if tails(*s)]
    sample=set()
    for _ in range(45000):
        s=weighted_draw(weighted)
        p=[]
        while True:
            i,j,k,d,lim=s
            p.append(F[i][j])
            if k==2: break
            s=weighted_draw([(st,tails(*st)) for st in children(*s) if tails(*st)])
        sample.add(tuple(sorted(p)))
    for p in sample: cl(list(p))
    print("sampled clauses",len(sample),flush=True)

def qpath(p):
    w=[p[k//2] if not k%2 else p[-1-k//2] for k in range(10)]
    return {T[u][v] for u,v in zip(w,w[1:])}
q=sorted(Q,key=o.index)
i,r=qpath(q),qpath(q[::-1])
cases=[(t,) for t in sorted(i&r)]+[(s,t) for s in sorted(i-r) for t in sorted(r-i)]
assert len(cases)==21
cl(list(i)); cl(list(r))
S.set_phases([t if t in B else -t for t in range(1,781)])

def cert(blue):
    b={(i,j) for i,j in E if F[i][j] in blue}
    @cache
    def walk(lo,hi,last,k,low):
        if not k: return 1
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
print("zero/one-defect red paths:",zero,npaths-zero,"single-addition cycles:",single,
      "vars,clauses,seconds:",top,S.nof_clauses(),round(monotonic()-start,1),flush=True)

proved={p:-1 for p in cases}
found=False
unknown={}
last=monotonic()
# Establish a certified baseline first; then distribute work between
# increasing the common baseline and ruling out particular cap-18 cases.
roundno=0
while monotonic()-start<275 and min(proved.values())<18 and not found:
    low=min(proved.values())
    g=min(18,6 if low<0 else low+1)
    jobs=[((),g)]
    rem=sorted((p for p in cases if proved[p]<18),
               key=lambda p:(-len(p),unknown.get((p,18),0),p))
    for p in rem:
        if proved[p]<g: jobs.append((p,g))
        if g<18: jobs.append((p,18))
    for p,k in jobs:
        if monotonic()-start>=275: break
        if (p and proved[p]>=k) or (not p and min(proved.values())>=k): continue
        ass=[-ca.rhs[k],-cd.rhs[k+11],*p]
        S.conf_budget(min(10000,(2200 if p==() else 550)*(1+roundno//3)))
        ans=S.solve_limited(assumptions=ass)
        if ans is False:
            core=set(S.get_core() or [])
            assert core<=set(ass)
            cl([-t for t in core])
            pin=core.intersection(p)
            affected=[x for x in cases if pin<=set(x)]
            for x in affected: proved[x]=max(proved[x],k)
            if not pin or k==18:
                print("excluded through",k,"required",tuple(E[t-1] for t in sorted(pin)),
                      "common baseline",min(proved.values()),"seconds",round(monotonic()-start,1),flush=True)
        elif ans is True:
            blue={v for v in S.get_model() if 1<=v<=780}
            a,d=len(blue-B),len(B-blue)
            counts,edges=cert(blue)
            print("cut,A,D,(I,R,C)",cut,a,d,counts,flush=True)
            assert counts==(0,0,0) and a<=k and d<=a+11
            print("RELABELED BLUE EDGES",edges,flush=True)
            found=True
            break
        else: unknown[p,k]=unknown.get((p,k),0)+1
        if monotonic()-last>40:
            print("progress baseline,max,branches dead at 18,conflicts:",
                  min(proved.values()),max(proved.values()),sum(v==18 for v in proved.values()),
                  S.accum_stats()['conflicts'],flush=True)
            last=monotonic()
    roundno+=1
print("RESULT: cuts 1/39 common excluded cap",min(proved.values()),"by sufficient Q additions:",
      [(tuple(E[t-1] for t in p),k) for p,k in proved.items()],"found",found,flush=True)
S.delete()
ca.delete()
cd.delete()
```
