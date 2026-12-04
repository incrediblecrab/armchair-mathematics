```python
from itertools import combinations
from functools import cache
from time import monotonic
from collections import Counter
from pysat.solvers import Solver

start = monotonic()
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
M = list(range(8,32))
first,center,last = M[:8],M[8:16],M[16:]
J = list(range(32,40))+list(range(8))
H = {T[i][j] for i,j in combinations(M,2)}
rect = {T[i][j] for i in first for j in last}
tri = (H&B)-rect
assert len(B)==507 and len(tri)==56 and len(rect)==64
assert all((T[i][j] in red)==(j-i<=8) for i,j in combinations(M,2))
S = Solver(name='cadical195')
cl = S.add_clause
top = 780
def new():
    global top
    top+=1
    return top

def merge(a,b,cap):
    if len(a)==1: return b[:cap+1]
    if len(b)==1: return a[:cap+1]
    p,q=len(a)-1,len(b)-1
    r=min(p+q,cap)
    c=(0,)+tuple(new() for _ in range(r))
    for i in range(min(r,p)+1):
        for j in range(min(r-i,q)+1):
            k=i+j
            if k:
                cl(([-a[i]] if i else [])+([-b[j]] if j else [])+[c[k]])
            if k<r:
                cl(([a[i+1]] if i<p else [])+([b[j+1]] if j<q else [])+[-c[k+1]])
    return c
@cache
def total(xs,cap):
    if len(xs)<=1: return (0,)+xs
    m=len(xs)//2
    return merge(total(xs[:m],cap),total(xs[m:],cap),cap)
def cnt(xs,cap):
    return total(tuple(sorted(xs)),cap)
def tree(arr,cap):
    if not arr: return (0,)
    if len(arr)==1: return arr[0]
    m=len(arr)//2
    return merge(tree(arr[:m],cap),tree(arr[m:],cap),cap)
def equal(a,b):
    assert len(a)==len(b)
    for x,y in zip(a[1:],b[1:]):
        if x!=y: cl([-x,y]); cl([x,-y])

# This run tests cut zero, the only cut not excluded by turns 2--10.
# No previously reported cut-zero exclusion is assumed.
diag={s:cnt((T[i][j] for i,j in combinations(M,2) if i+j==s and j-i<=8),19)
      for s in range(16,64)}
am=cnt(red&H,19)
for shift in (0,1):
    equal(am,tree([merge(diag.get(s,(0,)),diag.get(s+1,(0,)),19)
                   for s in range(15+shift,64,2)],19))
ax=cnt(red-H,19)
A=merge(am,ax,19)
rd={u:cnt((-T[u][v] for v in last),19) for u in first}
cd={v:cnt((-T[u][v] for u in first),19) for v in last}
dr=tree(list(rd.values()),19)
equal(dr,tree(list(cd.values()),19))
dl={c:cnt((-T[b][c] for b in first if T[b][c] in B),19) for c in center}
du={c:cnt((-T[c][d] for d in last if T[c][d] in B),19) for c in center}
dc=tree([merge(dl[c],du[c],19) for c in center],19)
dm=merge(dr,dc,19)
D=merge(dm,cnt((-t for t in B-H),30),30)
cl([-A[19]]); cl([-D[30]])
for k in range(1,20): cl([-dm[k],am[k]])
for k in range(12,30): cl([-D[k],A[k-11]])
cl([T[i][j] for i,j in combinations(Q,2)])

two={(i,j):new() for i,j in E if j-i>=2}
for i,h,j in combinations(V,3):
    cl([-T[i][h],-T[h][j],two[i,j]])
    if h-i>=2 and j-h>=2: cl([-T[i][j],-two[i,h],-two[h,j]])
single=0
for i,j,h,k,l in combinations(V,5):
    cyc=(T[i][j],T[j][h],T[h][k],T[k][l],T[i][l])
    nr=sum(t in red for t in cyc)
    assert nr
    if nr==1:
        cl([-t for t in cyc])
        single+=1

X,Y={},{}
for d in range(1,40):
    for i in range(40-d):
        j=i+d
        e=T[i][j]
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

def alt(vs):
    return [vs[h//2] if h%2==0 else vs[-1-h//2] for h in range(len(vs))]
def path(vs):
    p=alt(vs)
    return tuple(sorted(T[u][v] for u,v in zip(p,p[1:])))

# A red edge spanning a nine-vertex middle window forces an
# addition on its canonical continuation, in both endpoint roles.
for i in range(8,24):
    for vs in (M[i-8:i+1],list(reversed(M[i-8:i+1]))):
        assert len(vs)==9
        es=path(vs)
        assert set(es)<=red
        sums=sorted({sum(E[t-1]) for t in es})
        assert len(sums)==2 and sums[1]==sums[0]+1
        g=merge(diag[sums[0]],diag[sums[1]],19)[1]
        assert set(es)=={t for t in red&H if sum(E[t-1]) in sums}
        x=vs[0]
        for y in (range(x+9,40) if x==i else range(x-8)):
            cl([T[x][y],g])
            cl([T[x][y],*es])

front={v:cnt((T[v][b] for b in first),8) for v in J}
back={v:cnt((T[v][d] for d in last),8) for v in J}
hf={v:cnt((T[v][b] for b in first[:6]),6) for v in J}
hb={v:cnt((T[v][d] for d in last[-6:]),6) for v in J}
missing={v:cnt((-T[v][w] for w in M if T[v][w] in B),24) for v in J}
leftreach,rightreach={},{}
for c in center:
    for v in J:
        for nodes,arr,store in ((first,dl[c],leftreach),(last,du[c],rightreach)):
            pot=[u for u in nodes if T[u][c] in B]
            if not pot: continue
            g=store[v,c]=new()
            contacts=cnt((T[v][u] for u in pot),8)
            for u in pot: cl([-T[v][u],-T[c][u],g])
            for k in range(1,len(contacts)): cl([g,-contacts[k],arr[k]])

bp={}
for j,y in enumerate(J):
    for i,x in enumerate(J[:j]):
        e=bp[i,j,1]=T[x][y]
        for k in range(2,min(3,j-i)+1):
            g=bp[i,j,k]=new()
            for h in range(i+k-1,j): cl([-bp[i,h,k-1],-T[J[h]][y],g])
        for c in center:
            if (y,c) in leftreach and (x,c) in rightreach:
                cl([-e,-leftreach[y,c],-rightreach[x,c]])
        for f in range(7):
            for b in range(7):
                cost=max(0,f+b-5)**2//4
                if cost: cl([-e,-hf[y][f],-hb[x][b],dc[cost]])
        if j-i>=2:
            g=bp[i,j,2]
            for f in range(1,9):
                for b in range(1,9):
                    cl([-g,-front[y][f],-back[x][b]]+
                       ([dr[f*b]] if f*b<=18 else []))
            for u in first:
                for k in range(1,9): cl([-g,-T[y][u],-back[x][k],rd[u][k]])
            for v in last:
                for k in range(1,9): cl([-g,-T[x][v],-front[y][k],cd[v][k]])
        shared=sum(T[x][w] in B and T[y][w] in B for w in M)
        for k in range(1,min(3,j-i)+1):
            need=shared-9*(3-k)
            for a in range(need):
                ca,cb=missing[x],missing[y]
                cl([-bp[i,j,k]]+([ca[a+1]] if a+1<len(ca) else [])+
                   ([cb[need-a]] if need-a<len(cb) else []))
            if k==3:
                for w in M: cl([-bp[i,j,k],-T[x][w],-T[y][w]])

ls=list(range(8))
rs=list(range(39,31,-1))
ends={}
for i,x in enumerate(ls):
    for j,y in enumerate(rs):
        for side in (0,1):
            for r in range(2,min(9,i+j+2)+1):
                g=ends[i,j,side,r]=new()
                if r==2: cl([T[x][y],g])
                else:
                    prev=([ends[a,j,1,r-1] for a in range(i) if (a,j,1,r-1) in ends]
                          if side==0 else
                          [ends[i,b,0,r-1] for b in range(j) if (i,b,0,r-1) in ends])
                    for p in prev: cl([T[x][y],-p,g])
for side,vs in enumerate((ls,rs)):
    for pos,v in enumerate(vs):
        for r in range(1,10):
            guard=[]
            if r>1:
                pp=[g for (i,j,s,h),g in ends.items()
                    if s==side and h==r and (i if not side else j)==pos]
                if not pp: continue
                q=new()
                for g in pp: cl([-g,q])
                guard=[-q]
            k=10-r
            for x in M:
                step=1 if side else -1
                av=[x+step*h for h in range(9) if x+step*h in M]
                if len(av)<k: continue
                base=guard+[T[v][x]]
                if k==1:
                    cl(base); continue
                ps=[path([x]+av[1+off:off+k]) for off in range(len(av)-k+1)]
                assert sum(map(len,ps))==len(set().union(*ps))
                for p in ps: cl(base+list(p))
                local=cnt((T[u][w] for u,w in combinations(av,2)),19)
                cl(base+[local[len(ps)]])

def cert(blue):
    b={e for e in E if T[e[0]][e[1]] in blue}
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
assert cert(B)[0]==(1,1,0)
cl(list(path(Q))); cl(list(path(Q[::-1])))
S.set_phases([t if t in B else -t for t in range(1,781)])
print("original cut; variables, clauses, setup seconds:",
      top,S.nof_clauses(),round(monotonic()-start,1),flush=True)

live={(m,d) for m in range(19) for d in range(m+1)}
def mbox(m):
    return ({am[m]} if m else set())|{-am[m+1],-ax[19-m],-dm[m+1]}
def dbox(d):
    return ({dr[d]} if d else set())|{-dr[d+1]}
def held(m,d,lit):
    for arr,val in ((am,m),(dr,d)):
        if abs(lit) in arr[1:]: return (val>=arr.index(abs(lit)))==(lit>0)
    for arr,cap in ((ax,18-m),(dm,m),(dc,m-d)):
        if lit<0 and -lit in arr[1:]: return cap<arr.index(-lit)
    raise AssertionError(lit)
found=False
lap=0
lastprint=monotonic()
while live and not found and monotonic()-start<275:
    jobs=[set()]+[mbox(m) for m in range(18,-1,-1)]+[dbox(d) for d in range(18,-1,-1)]
    jobs.extend(mbox(m)|dbox(d)|{-dc[m-d+1]} for m,d in sorted(live,key=lambda z:(-z[1],z[0])))
    for ass in jobs:
        if monotonic()-start>=275 or not live: break
        if not any(all(held(m,d,t) for t in ass) for m,d in live): continue
        S.conf_budget(min(10000,(1000 if len(ass)<=2 else 450)*(lap+1)))
        ans=S.solve_limited(assumptions=sorted(ass))
        if ans is True:
            blue={v for v in S.get_model() if 1<=v<=780}
            counts,edges=cert(blue)
            a,d=len(blue-B),len(B-blue)
            assert counts==(0,0,0) and a<=18 and d<=a+11
            print("CERTIFIED COUNTEREXAMPLE cut,A,D,(I,R,C)",0,a,d,counts,
                  "RELABELED BLUE EDGES",edges,flush=True)
            found=True; break
        if ans is False:
            core=set(S.get_core() or [])
            assert core<=ass
            gone={(m,d) for m,d in live if all(held(m,d,t) for t in core)}
            cl([-t for t in core])
            live-=gone
        if monotonic()-lastprint>40:
            print("original cut excluded boxes",190-len(live),"/190; live by m",
                  sorted(Counter(m for m,d in live).items()),flush=True)
            lastprint=monotonic()
    lap+=1
print("RESULT: original cut excluded",not live,"excluded boxes",190-len(live),
      "found",found,"remaining d by m",
      {m:sorted(d for j,d in live if j==m) for m in range(19) if any(j==m for j,d in live)},flush=True)
S.delete()
```
