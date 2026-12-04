```python
from itertools import combinations
from functools import cache
from time import monotonic
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()
n = 40
V = range(n)
E = list(combinations(V, 2))
T = [[0]*n for _ in V]
for t,(i,j) in enumerate(E,1):
    T[i][j] = T[j][i] = t

L = (0,6,0,6,0,6,0,0)
U = (7,7,1,7,1,7,1,7)
Q = (0,2,4,6,7,32,33,35,37,39)
def seed(i,j):
    a,r = divmod(i,8)
    b,s = divmod(j,8)
    if a == b: return False
    if (a,b) == (0,1): return L[r] <= s
    if (a,b) in ((1,2),(2,3)): return r < s
    if (a,b) == (3,4): return r <= U[s]
    if (a,b) == (0,4): return L[r]+2 > U[s]
    return True

B = {T[i][j] for i,j in E if seed(i,j)}
red = set(range(1,781))-B
assert len(B)==507 and {T[39-i][39-j] for i,j in E if T[i][j] in B}==B
assert all(T[i][j] in red for i,j in combinations(Q,2))
S = Solver(name='cadical195')
cl = S.add_clause
top = 780
def new():
    global top
    top += 1
    return top

sel = [new() for _ in V]
cl(sel)
for a,b in combinations(sel,2):
    cl([-a,-b])

def total(xs,cap):
    if len(xs)==1: return [0,xs[0]]
    m=len(xs)//2
    a,b=total(xs[:m],cap),total(xs[m:],cap)
    p,q=len(a)-1,len(b)-1
    r=min(p+q,cap)
    z=[0]+[new() for _ in range(r)]
    for i in range(min(p,r)+1):
        for j in range(min(q,r-i)+1):
            k=i+j
            if k:
                cl(([-a[i]] if i else [])+([-b[j]] if j else [])+[z[k]])
            if k<r:
                cl(([a[i+1]] if i<p else [])+([b[j+1]] if j<q else [])+[-z[k+1]])
    return z

A=total(sorted(red),19)
D=total([-t for t in sorted(B)],30)
cl([-A[19]])
cl([-D[30]])
for k in range(12,30):
    cl([-D[k],A[k-11]])
cl([T[i][j] for i,j in combinations(Q,2)])

# Compress all 658008 perimeters: split a four-edge increasing path
# at its middle vertex into two two-edge increasing paths.
two={(i,j):new() for i,j in E if j-i>=2}
for i,h,j in combinations(V,3):
    cl([-T[i][h],-T[h][j],two[i,j]])
    if h-i>=2 and j-h>=2:
        cl([-two[i,h],-two[h,j],-T[i][j]])
single=0
for i,j,h,k,l in combinations(V,5):
    cyc=(T[i][j],T[j][h],T[h][k],T[k][l],T[i][l])
    nr=sum(t in red for t in cyc)
    assert nr
    if nr==1:
        cl([-t for t in cyc])
        single+=1

# X(i,j,k): a left-first red path of order k in the clockwise arc
# [i,j], with first vertex i. Y fixes first vertex j, right-first.
# One-way implications suffice: every actual path forces its variable.
X,Y={},{}
gap={}
for d in range(39,0,-1):
    for i in V:
        j=(i+d)%n
        if d==39:
            gap[i,j]=sel[i]
        else:
            g=gap[i,j]=new()
            h=gap[i,(j+1)%n]
            cl([-h,g])
            cl([-sel[(j+1)%n],g])
            cl([-g,h,sel[(j+1)%n]])

for d in range(1,40):
    for i in V:
        j=(i+d)%n
        im=(i+1)%n
        jm=(j-1)%n
        e=T[i][j]
        for k in range(2,min(9,d+1)+1):
            x=X[i,j,k]=new()
            y=Y[i,j,k]=new()
            if d>=k:
                cl([-X[i,jm,k],x])
                cl([-Y[im,j,k],y])
            if k==2:
                cl([e,x])
                cl([e,y])
            else:
                cl([e,-Y[im,j,k-1],x])
                cl([e,-X[i,jm,k-1],y])
        if d>=9:
            g=gap[i,j]
            cl([-g,e,-Y[im,j,9]])
            cl([-g,e,-X[i,jm,9]])

# Seed-independent consequence: the cyclic blue neighbors of each z
# have three increasing-path levels, each a red clique of size <=9.
for z in V:
    o=[(z+i)%n for i in range(1,n)]
    rank={v:[new() for _ in range(3)] for v in o}
    for v in o:
        e=T[z][v]
        cl([-e,*rank[v]])
        for r in rank[v]: cl([-r,e])
        for r,t in combinations(rank[v],2): cl([-r,-t])
    for u,v in combinations(o,2):
        e=T[u][v]
        cl([-e,-T[z][u],-rank[v][0]])
        cl([-e,-rank[u][2],-T[z][v]])
        cl([-e,-rank[u][1],-rank[v][1]])
    for r in range(3):
        enc=CardEnc.atmost([rank[v][r] for v in o],9,top_id=top,
                           encoding=EncType.seqcounter)
        top=enc.nv
        S.append_formula(enc.clauses)

# The two paths on Q for each induced order give explicit gap-wide
# clauses in addition to the complete interval encoding.
seen=set()
for c in V:
    o=sorted(Q,key=lambda v:(v-c)%n)
    for p in (o,o[::-1]):
        walk=[p[t//2] if t%2==0 else p[-1-t//2] for t in range(10)]
        clause=(-gap[o[0],o[-1]],*sorted(T[u][v] for u,v in zip(walk,walk[1:])))
        if clause not in seen:
            seen.add(clause)
            cl(list(clause))

def cert(c,blue):
    o=[(c+i)%n for i in V]
    b={(i,j) for i,j in E if T[o[i]][o[j]] in blue}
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

assert cert(0,B)[0]==(1,1,0) and cert(1,B)[0]==(207,16,0)
prior=set(range(16,25))
dead=prior.copy()
for c in prior: cl([-sel[c]])
S.set_phases([t if t in B else -t for t in range(1,781)])
print("ready: variables, clauses, redundant single-addition perimeters, seconds",
      top,S.nof_clauses(),single,round(monotonic()-start,1),flush=True)

stops=Counter()
found=False
passes=0
last=monotonic()
while monotonic()-start<275 and len(dead)<40 and not found:
    branches=[None]+[c for c in range(15,-1,-1) if c not in dead]
    for c in branches:
        if monotonic()-start>=275: break
        S.conf_budget(min(3500,350*(1+passes)))
        ans=S.solve_limited(assumptions=[] if c is None else [sel[c]])
        if ans is None:
            stops[c]+=1
        elif ans is False:
            if c is None:
                dead.update(V)
                print("joint UNSAT",flush=True)
                break
            for v in {c,(-c)%n}:
                dead.add(v)
                cl([-sel[v]])
            print("excluded",c,(-c)%n,"elapsed",round(monotonic()-start,1),flush=True)
        else:
            pos={v for v in S.get_model() if v>0}
            cut,=[v for v in V if sel[v] in pos]
            blue=pos.intersection(range(1,781))
            a,d=len(blue-B),len(B-blue)
            counts,edges=cert(cut,blue)
            print("cut,A,D,(I,R,C)",cut,a,d,counts,flush=True)
            assert counts==(0,0,0) and a<=18 and d<=a+11
            print("RELABELED BLUE EDGES",edges,flush=True)
            found=True
            break
        if monotonic()-last>40:
            print("progress: excluded, budget stops, elapsed",
                  len(dead),sum(stops.values()),round(monotonic()-start,1),flush=True)
            last=monotonic()
    passes+=1
print("RESULT: new exclusions",sorted(dead-prior),"all exclusions",sorted(dead),
      "unresolved",sorted(set(V)-dead) if not found else None,"found",found,flush=True)
S.delete()
```
