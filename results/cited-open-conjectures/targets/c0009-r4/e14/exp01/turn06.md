```python
from itertools import combinations
from functools import cache
from time import monotonic
from random import Random
from pysat.solvers import Solver

start = monotonic()
rng = Random(60407)
N = 40
V = range(N)
E = list(combinations(V, 2))
T = [[0]*N for _ in V]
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
o = list(range(1,40))+[0]
F = [[T[u][v] for v in o] for u in o]
middle = {T[i][j] for i,j in combinations(range(8,32),2)}
assert all((T[i][j] in red)==(j-i<=8) for i,j in combinations(range(8,32),2))

S = Solver(name='cadical195')
cl = S.add_clause
top = 780
def new():
    global top
    top += 1
    return top

@cache
def tot(xs,cap):
    if not xs: return (0,)
    if len(xs)==1: return (0,xs[0])
    h=len(xs)//2
    a,b=tot(xs[:h],cap),tot(xs[h:],cap)
    p,q=len(a)-1,len(b)-1
    r=min(p+q,cap)
    z=(0,)+tuple(new() for _ in range(r))
    for i in range(min(p,r)+1):
        for j in range(min(q,r-i)+1):
            k=i+j
            if k:
                cl(([-a[i]] if i else [])+([-b[j]] if j else [])+[z[k]])
            if k<r:
                cl(([a[i+1]] if i<p else [])+([b[j+1]] if j<q else [])+[-z[k+1]])
    return z

def counter(ts,positive,cap):
    return tot(tuple(t if positive else -t for t in sorted(ts)),cap)
am=counter(red&middle,True,19)
ao=counter(red-middle,True,19)
dm=counter(B&middle,False,30)
dd=counter(B,False,30)
cl([-dd[30]])
for arr in (am,ao): cl([-arr[19]])
for k in range(1,19): cl([-am[k],-ao[19-k]])

two={(i,j):new() for i,j in E if j-i>=2}
for i,h,j in combinations(V,3):
    cl([-T[i][h],-T[h][j],two[i,j]])
    if h-i>=2 and j-h>=2: cl([-T[i][j],-two[i,h],-two[h,j]])
for i,j,h,k,l in combinations(V,5):
    cyc=(T[i][j],T[j][h],T[h][k],T[k][l],T[i][l])
    nr=sum(t in red for t in cyc)
    assert nr
    if nr==1: cl([-t for t in cyc])

X,Y={},{}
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

# On any m ordered vertices, avoidance of even ONE orientation implies
# at least binom(m-8,2) blue edges, by the eight extremal peeling rounds
# starting in the corresponding direction. Edges not embeddable as
# pattern edges in that orientation can ALL be set red without harm.
pattern=[0,9,1,8,2,7,3,6,4,5]
@cache
def active(m,rev):
    p=[9-v if rev else v for v in pattern]
    ranks=[tuple(sorted(e)) for e in zip(p,p[1:])]
    return [(u,v) for u,v in combinations(range(m),2)
            if any(u>=a and v-u>=b-a and m-1-v>=9-b for a,b in ranks)]

def balance(vertices,rev):
    m=len(vertices)
    H={T[vertices[u]][vertices[v]] for u,v in active(m,rev)}
    aa=H&red
    bb=H&B
    slack=len(bb)-(m-8)*(m-9)//2
    if slack>=29: return
    a=counter(aa,True,19)
    d=counter(bb,False,30)
    # D_active <= A_active + slack. More than 18 actual additions
    # are impossible, including on every projected vertex set.
    for k in range(len(d)):
        h=k-slack
        if h<=0: continue
        antecedent=[-d[k]] if k else []
        if h>=len(a) or h>18:
            cl(antecedent)
            break
        cl(antecedent+[a[h]])

regions={tuple(o),tuple(range(8,32)),tuple(sorted(Q,key=o.index))}
for length in (10,12,16,20,23):
    for a in range(8,33-length,2 if length!=23 else 1):
        regions.add(tuple(range(a,a+length)))
for k in (8,16,24,32):
    for j in (-2,0,2):
        a=k+j
        if a>=10: regions.add(tuple(o[:a]))
        if 40-a>=10: regions.add(tuple(o[a:]))
# These nonconsecutive sets preserve the actual cut, including when
# 0 is present. The inequalities do not require consecutive vertices.
for u in Q:
    regions.add(tuple(sorted([u,*range(8,32)],key=o.index)))
for vs in sorted(regions,key=lambda x:(len(x),x)):
    for rev in (False,True): balance(vs,rev)

@cache
def tails(i,j,k,s,budget):
    budget-=int(F[i][j] in B)
    if budget<0: return 0
    if k==2: return 1
    if s==0:
        return sum(tails(h,j,k-1,1,budget) for h in range(i+1,j-k+3))
    return sum(tails(i,h,k-1,0,budget) for h in range(i+k-2,j))
@cache
def nexts(i,j,k,s,budget):
    budget-=int(F[i][j] in B)
    states=(((h,j,k-1,1,budget) for h in range(i+1,j-k+3)) if s==0 else
            ((i,h,k-1,0,budget) for h in range(i+k-2,j)))
    return tuple((st,tails(*st)) for st in states if tails(*st))
roots=[(i,j,10,s,0) for i in range(31) for j in range(i+9,40) for s in (0,1)]
def emit(st,es):
    i,j,k,_,_=st
    es=es+(F[i][j],)
    if k==2: cl(list(es))
    else:
        for ch,_ in nexts(*st): emit(ch,es)
for st in roots:
    if tails(*st): emit(st,())
assert sum(tails(*st) for st in roots)==223
def draw(opts,total):
    p=rng.randrange(total)
    for st,w in opts:
        if p<w: return st
        p-=w
    raise AssertionError
# Stratify by outer edge and orientation, rather than permitting a
# few high-multiplicity outer edges to consume the sample.
sample=set()
for i,j,k,s,_ in roots:
    st=(i,j,k,s,1)
    w=tails(*st)
    if not w: continue
    if w<100:
        emit(st,())
        continue
    for _ in range(150):
        t=st
        es=[]
        while True:
            u,v,k,_,_=t
            es.append(F[u][v])
            if k==2: break
            t=draw(nexts(*t),tails(*t))
        sample.add(tuple(sorted(es)))
for es in sample: cl(list(es))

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

print("cut 1 and mirror 39; regions, vars, clauses, setup seconds:",
      len(regions),top,S.nof_clauses(),round(monotonic()-start,1),flush=True)
S.set_phases([t if t in B else -t for t in range(1,781)])
# In a cap-k case with exactly m additions inside the 24 middle
# vertices, there are <=k-m other additions. Conversely these boxes
# cover all repairs. D_middle<=m also follows by saturation of that
# interval: the seed has exactly binom(24-8,2)=120 middle blue edges.
assert len(B&middle)==120
def box(m,k):
    return [-am[m+1],-ao[k-m+1],-dm[m+1],-dd[k+12]]
proved={m:max(13,m-1) for m in range(19)}
found=False
laps=0
last=monotonic()
while monotonic()-start<275 and min(proved.values())<18 and not found:
    order=sorted(range(19),key=lambda m:(-abs(m-9),m))
    for m in order:
        if monotonic()-start>=275: break
        if proved[m]>=18: continue
        k=18 if laps%3!=1 else max(m,proved[m]+1)
        ass=box(m,k)
        S.conf_budget(min(10000,800*(1+laps//2)))
        ans=S.solve_limited(assumptions=ass)
        if ans is False:
            core=set(S.get_core() or [])
            assert core<=set(ass)
            cl([-t for t in core])
            # Proved UNSAT also for every tighter box, by monotonicity.
            for j in range(19):
                if -am[m+1] in core and j>m: continue
                if -dm[m+1] in core and j>m: continue
                hi=18
                if -ao[k-m+1] in core: hi=min(hi,j+k-m)
                if -dd[k+12] in core: hi=min(hi,k)
                proved[j]=max(proved[j],hi)
            print("UNSAT middle cap, other cap, deletion cap:",m,k-m,k+11,
                  "exact-m cap-18 exclusions",[j for j in range(19) if proved[j]==18],
                  "sec",round(monotonic()-start,1),flush=True)
        elif ans is True:
            blue={t for t in S.get_model() if 1<=t<=780}
            a,d=len(blue-B),len(B-blue)
            counts,edges=cert(blue)
            print("cut,A,D,m,(I,R,C)",1,a,d,len((blue-B)&middle),counts,flush=True)
            assert counts==(0,0,0) and a<=18 and d<=a+11
            print("RELABELED BLUE EDGES",edges,flush=True)
            found=True
            break
        if monotonic()-last>40:
            print("progress exact-m excluded caps:",list(proved.values()),flush=True)
            last=monotonic()
    laps+=1
print("RESULT: cuts 1/39, excluded total-addition cap at each exact middle count 0..18:",
      list(proved.values()),"found",found,flush=True)
S.delete()
```
