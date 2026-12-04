```python
from itertools import combinations
from functools import cache
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()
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

# Cuts 1 and 39 are equivalent by reflection of the seed.
cut = 1
o = [(cut+i)%n for i in V]
S = Solver(name='cadical195')
cl = S.add_clause
top = 780
def new():
    global top
    top += 1
    return top

def merge(a,b,cap):
    p,q = len(a)-1,len(b)-1
    r = min(p+q,cap)
    z = [0]+[new() for _ in range(r)]
    for i in range(min(p,r)+1):
        for j in range(min(q,r-i)+1):
            k=i+j
            if k:
                cl(([-a[i]] if i else [])+([-b[j]] if j else [])+[z[k]])
            if k<r:
                cl(([a[i+1]] if i<p else [])+([b[j+1]] if j<q else [])+[-z[k+1]])
    return z
def total(xs,cap):
    if len(xs)==1: return [0,xs[0]]
    m=len(xs)//2
    return merge(total(xs[:m],cap),total(xs[m:],cap),cap)

A = total(sorted(red),19)
D = total([-t for t in sorted(B)],30)
cl([-A[19]])
cl([-D[30]])
for k in range(12,30): cl([-D[k],A[k-11]])
cl([T[i][j] for i,j in combinations(Q,2)])

two = {(i,j):new() for i,j in E if j-i>=2}
for i,h,j in combinations(V,3):
    cl([-T[i][h],-T[h][j],two[i,j]])
    if h-i>=2 and j-h>=2:
        cl([-two[i,h],-two[h,j],-T[i][j]])
for i,j,h,k,l in combinations(V,5):
    cyc = (T[i][j],T[j][h],T[h][k],T[k][l],T[i][l])
    nr=sum(t in red for t in cyc)
    assert nr
    if nr==1: cl([-t for t in cyc])

# Exact extremal peeling. A surviving edge can be extended in reverse
# round order, alternately on the right and left, to a red path of
# order 10. Thus either peeling direction must exhaust all edges.
# Every occupied slot removes exactly one edge. The 284 slots have
# exactly 284-(273-A+D) = 11+A-D misses, in EACH peeling direction.
def peel(firstrow):
    prev = {(i,j):-T[o[i]][o[j]] for i,j in E}
    miss = []
    for r in range(8):
        row = firstrow ^ bool(r%2)
        groups = {}
        for (i,j),lit in prev.items():
            groups.setdefault(i if row else j,[]).append((i,j,lit))
        assert len(groups)==39-r
        nxt = {}
        for line in groups.values():
            line.sort(key=lambda t:-t[1] if row else t[0])
            acc = None
            for i,j,lit in line:
                if acc is None:
                    acc=lit
                    continue
                if r==7:
                    cl([-acc,-lit])
                else:
                    v=nxt[i,j]=new()
                    cl([-v,acc])
                    cl([-v,lit])
                    cl([v,-acc,-lit])
                v=new()
                cl([-acc,v])
                cl([-lit,v])
                cl([-v,acc,lit])
                acc=v
            miss.append(-acc)
        prev=nxt
    assert len(miss)==284
    M=total(miss,30)
    H=merge(D,M,30)
    for k in range(1,31):
        if k<=11: cl([H[k]])
        else:
            cl([-H[k],A[k-11]])
            cl([H[k],-A[k-11]])
peel(True)
peel(False)

for z in V:
    cyc=[(z+i)%n for i in range(1,n)]
    rank={v:[new() for _ in range(3)] for v in cyc}
    for v in cyc:
        e=T[z][v]
        cl([-e,*rank[v]])
        for r in rank[v]: cl([-r,e])
        for r,t in combinations(rank[v],2): cl([-r,-t])
    for u,v in combinations(cyc,2):
        e=T[u][v]
        cl([-e,-T[z][u],-rank[v][0]])
        cl([-e,-rank[u][2],-T[z][v]])
        cl([-e,-rank[u][1],-rank[v][1]])
    for r in range(3):
        enc=CardEnc.atmost([rank[v][r] for v in cyc],9,top_id=top,
                           encoding=EncType.seqcounter)
        top=enc.nv
        S.append_formula(enc.clauses)

def seedpaths(order):
    def rec(lo,hi,last,k,low,path):
        if not k:
            yield path
            return
        for x in (range(lo,hi-k+2) if low else range(lo+k-1,hi+1)):
            t=T[order[x]][last] if last>=0 else 0
            if t not in B:
                yield from rec(x+1 if low else lo,hi if low else x-1,
                               order[x],k-1,not low,path+((t,) if t else ()))
    return list(rec(0,39,-1,10,True,()))
pi,pr=seedpaths(o),seedpaths(o[::-1])
assert (len(pi),len(pr))==(207,16)
for p in pi+pr: cl(list(p))

def qpath(p):
    w=[p[k//2] if not k%2 else p[-1-k//2] for k in range(10)]
    return {T[u][v] for u,v in zip(w,w[1:])}
q=sorted(Q,key=o.index)
i,r=qpath(q),qpath(q[::-1])
assert len(i&r)==5
cases=[(t,) for t in sorted(i&r)]+[(s,t) for s in sorted(i-r) for t in sorted(r-i)]
assert len(cases)==21
S.set_phases([t if t in B else -t for t in range(1,781)])

def cert(blue):
    b={(i,j) for i,j in E if T[o[i]][o[j]] in blue}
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
show=lambda p:tuple(E[t-1] for t in p)
print("cut 1, mirrored at 39; seed paths, vars, clauses, setup seconds:",
      (len(pi),len(pr)),top,S.nof_clauses(),round(monotonic()-start,1),flush=True)

dead=set()
found=False
passes=0
last=monotonic()
while monotonic()-start<275 and len(dead)<len(cases) and not found:
    for case in [()]+cases:
        if monotonic()-start>=275 or len(dead)==len(cases): break
        if case in dead: continue
        S.conf_budget(min(4500,350*(1+passes)))
        ans=S.solve_limited(assumptions=list(case))
        if ans is False:
            core=set(S.get_core() or [])
            assert core<=set(case)
            cl([-t for t in core])
            newly={p for p in cases if core<=set(p)}-dead
            dead.update(newly)
            print("UNSAT additions",show(sorted(core)),"covered",len(dead),"/21",
                  "seconds",round(monotonic()-start,1),flush=True)
        elif ans is True:
            blue={v for v in S.get_model() if 1<=v<=780}
            a,d=len(blue-B),len(B-blue)
            counts,edges=cert(blue)
            print("cut,A,D,(I,R,C)",cut,a,d,counts,flush=True)
            assert a<=18 and d<=a+11 and counts==(0,0,0)
            print("RELABELED BLUE EDGES",edges,flush=True)
            found=True
            break
        if monotonic()-last>45:
            print("progress",len(dead),"/21 branches, conflicts",S.accum_stats()['conflicts'],
                  "elapsed",round(monotonic()-start,1),flush=True)
            last=monotonic()
    passes+=1
print("RESULT: cuts 1/39 excluded",len(dead)==21,"found",found,
      "unresolved addition cases",[show(p) for p in cases if p not in dead],flush=True)
S.delete()
```
