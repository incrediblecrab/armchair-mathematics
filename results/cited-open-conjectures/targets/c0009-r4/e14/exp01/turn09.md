```python
from itertools import combinations
from functools import cache
from collections import Counter
from time import monotonic
from random import Random
from pysat.solvers import Solver

start = monotonic()
rng = Random(9040718)
V = range(40)
E = list(combinations(V, 2))
T = [[0]*40 for _ in V]
for t,(i,j) in enumerate(E,1):
    T[i][j] = T[j][i] = t
L = (0,6,0,6,0,6,0,0)
U = (7,7,1,7,1,7,1,7)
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
mid = {T[i][j] for i,j in combinations(range(8,32),2)}
star = sorted(t for t in red if 0 in E[t-1])
o = list(range(1,40))+[0]
F = [[T[u][v] for v in o] for u in o]
assert len(B)==507 and len(mid&B)==120
assert [E[t-1][1] for t in star]==[1,2,3,4,5,6,7,32,33,35,37,39]
assert {T[39-i][39-j] for i,j in E if T[i][j] in B}==B

live = set(range(135)) | {
    136,137,138,144,145,146,161,162,169,170,192,193,225,226,
    256,257,258,259,260,261,262,265,266,272,273,274,277,297,384,
    512,513,514,515,516,517,528,529,530,533,640,768,
    1024,1025,1026,1028,1029,1040,1041,1152,1280,1536,
    2048,2049,2050,2052,2053,2065,2176,2304,2560,3072}
assert len(live)==196
assert sorted(Counter(m.bit_count() for m in live).items())==[
    (0,1),(1,12),(2,52),(3,60),(4,42),(5,21),(6,7),(7,1)]

S = Solver(name='cadical195')
cl = S.add_clause
top = 780
def new():
    global top
    top+=1
    return top

# Encode exactly the surviving masks. Enumerate minimal partial
# assignments that have no extension among the 196 rows.
rows = sorted(live)
allrows = (1<<len(rows))-1
col = {t:sum(1<<j for j,m in enumerate(rows) if m>>i&1)
       for i,t in enumerate(star)}
for t in star: col[-t]=allrows^col[t]
nogoods=0
def visit(ix,possible,p):
    global nogoods
    if not possible:
        for i in range(len(p)):
            q=allrows
            for k,t in enumerate(p):
                if k!=i: q &= col[t]
            if not q: return
        cl([-t for t in p])
        nogoods+=1
        return
    for j in range(ix,len(star)):
        t=star[j]
        for lit in (t,-t):
            q=possible&col[lit]
            if q!=possible: visit(j+1,q,p+(lit,))
visit(0,allrows,())

def merge(a,b,cap):
    p,q=len(a)-1,len(b)-1
    r=min(p+q,cap)
    z=[0]+[new() for _ in range(r)]
    for i in range(min(r,p)+1):
        for j in range(min(r-i,q)+1):
            k=i+j
            if k:
                cl(([-a[i]] if i else [])+([-b[j]] if j else [])+[z[k]])
            if k<r:
                cl(([a[i+1]] if i<p else [])+([b[j+1]] if j<q else [])+[-z[k+1]])
    return z
def total(xs,cap):
    if not xs: return [0]
    if len(xs)==1: return [0,xs[0]]
    m=len(xs)//2
    return merge(total(xs[:m],cap),total(xs[m:],cap),cap)

am=total(sorted(red&mid),19)
ax=total(sorted(red-mid-set(star)),19)
outside=merge(am,ax,19)
st=total(star,13)
A=merge(st,outside,19)
dm=total([-t for t in sorted(B&mid)],30)
D=merge(dm,total([-t for t in sorted(B-mid)],30),30)
cl([-A[19]]); cl([-D[30]])
cl([am[2]]); cl([-am[12]])
for k in range(12,30): cl([-D[k],A[k-11]])
for k in range(1,13): cl([-dm[k],am[k]])
for z in V:
    ids={T[z][v] for v in V if v!=z}
    ar=st if z==0 else total(sorted(red&ids),18)
    dr=total([-t for t in sorted(B&ids)],28)
    off=len(B&ids)-27
    for k in range(len(ar)):
        h=k+off
        if h>0:
            cl(([-ar[k]] if k else [])+([dr[h]] if h<len(dr) else []))

two={(i,j):new() for i,j in E if j-i>=2}
for i,h,j in combinations(V,3):
    cl([-T[i][h],-T[h][j],two[i,j]])
    if h-i>=2 and j-h>=2: cl([-T[i][j],-two[i,h],-two[h,j]])
for i,j,h,k,l in combinations(V,5):
    cyc=(T[i][j],T[j][h],T[h][k],T[k][l],T[i][l])
    nr=sum(t in red for t in cyc)
    assert nr
    if nr==1: cl([-t for t in cyc])

# For a red pivot i->j, an outward extension first goes from i to
# the right of j; an inward extension first goes from j inside (i,j).
# Their vertex sets are disjoint, so any such extensions concatenate.
# Use the complementary pair for pivot j->i. This propagates the
# length-10 obstruction at every one of its nine edges, not just the first.
def extension(first, second, edge):
    # first OR (red(edge) AND second); False/True are explicit constants.
    if second is False: return first
    y=new()
    if first is not False: cl([-first,y])
    if second is True:
        cl([edge,y])
    else:
        cl([edge,-second,y])
    prefix=[-y]+([first] if first is not False else [])
    cl(prefix+[-edge])
    if second is not True: cl(prefix+[second])
    return y

inn,out={},{}
for d in range(1,40):
    for i in range(40-d):
        j=i+d
        for side in (0,1):
            u,v=(i+1,j) if side==0 else (i,j-1)
            for k in range(1,min(8,d-1)+1):
                old=inn.get((u,v,side,k),False)
                sub=True if k==1 else inn.get((u,v,1-side,k-1),False)
                inn[i,j,side,k]=extension(old,sub,F[u][v])
for d in reversed(range(1,40)):
    for i in range(40-d):
        j=i+d
        for side in (0,1):
            u,v=(i,j+1) if side==0 else (i-1,j)
            if u<0 or v>=40: continue
            for k in range(1,min(8,39-d)+1):
                old=out.get((u,v,side,k),False)
                sub=True if k==1 else out.get((u,v,1-side,k-1),False)
                out[i,j,side,k]=extension(old,sub,F[u][v])
for i,j in E:
    for side in (0,1):
        for k in range(9):
            a=True if k==0 else inn.get((i,j,side,k),False)
            b=True if k==8 else out.get((i,j,side,8-k),False)
            if a is False or b is False: continue
            cl([F[i][j]]+([] if a is True else [-a])+([] if b is True else [-b]))

# For a fixed anchor, a blue three-edge increasing path BETWEEN two
# blue neighbors closes a perimeter, even if neither internal vertex
# is an anchor neighbor. Propagate this in both directions from 0.
for seq in (o[:-1],o[-2::-1]):
    reach={}
    for j,v in enumerate(seq):
        reach[j,0]=T[0][v]
        for k in range(1,min(j,3)+1):
            q=reach[j,k]=new()
            for h in range(k-1,j):
                cl([-reach[h,k-1],-T[seq[h]][v],q])
            if k==3: cl([-q,-T[0][v]])

# With red 0--u and u<v in 1,...,39, a red 0--v cannot coexist
# with a left-first P8 starting at v. The resulting P10 would start
# u,0,v. A P9 starting at v alone forces 0--v blue.
def leftpath(v,k):
    # Position v-1 in the cut; the other extremum may be any w>v.
    i=v-1
    for w in range(v+1,40):
        j=w-1
        inner=inn.get((i,j,0,k-2),False)
        if inner is not False: yield F[i][j],inner
for v in range(1,40):
    for e,s in leftpath(v,9):
        cl([T[0][v],e,-s])
    for e,s in leftpath(v,8):
        for u in range(1,v):
            cl([T[0][u],T[0][v],e,-s])

def certificate(blue):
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
assert certificate(B)[0]==(207,16,0)
S.set_phases([t if t in B else -t for t in range(1,781)])
print("cut 1, mirrored at 39; prior mask nogoods, vars, clauses, setup seconds:",
      nogoods,top,S.nof_clauses(),round(monotonic()-start,1),flush=True)

# Work on the remaining masks only, also trying cubes that leave
# bits free. Exact totalizers make every generalized core a sound
# exclusion for all masks satisfying its threshold literal.
sx={t:i for i,t in enumerate(star)}
def implies(m,t):
    if abs(t) in sx:
        return bool(m>>sx[abs(t)]&1)==(t>0)
    if t<0 and -t in outside[1:]:
        return 18-m.bit_count()<outside.index(-t)
    if t>0 and t in st[1:]:
        return m.bit_count()>=st.index(t)
    raise AssertionError(t)
tries=Counter()
proofs=Counter()
serial=0
found=False
last=monotonic()
while live and not found and monotonic()-start<275:
    if serial%53==0:
        ass=[]
        m=None
    else:
        pool=rng.sample(sorted(live),min(35,len(live)))
        m=min(pool,key=lambda x:(tries[x],-x.bit_count(),rng.random()))
        h=m.bit_count()
        pos=[t for j,t in enumerate(star) if m>>j&1]
        neg=[-t for j,t in enumerate(star) if not(m>>j&1)]
        rng.shuffle(pos); rng.shuffle(neg)
        ass=pos+[-outside[19-h]]+neg
        if serial%13==0: ass=([st[h]] if h else [])+[-outside[19-h]]
        elif serial%7==0: ass=pos+[-outside[19-h]]
    tries[m]+=1
    serial+=1
    S.conf_budget(min(13000,1000+550*(tries[m]-1)))
    ans=S.solve_limited(assumptions=ass)
    if ans is True:
        blue={v for v in S.get_model() if 1<=v<=780}
        counts,edges=certificate(blue)
        a,d=len(blue-B),len(B-blue)
        assert counts==(0,0,0) and a<=18 and d<=a+11
        print("CERTIFIED COUNTEREXAMPLE cut,A,D,(I,R,C)",1,a,d,counts,
              "RELABELED BLUE EDGES",edges,flush=True)
        found=True
    elif ans is False:
        core=set(S.get_core() or [])
        assert core<=set(ass)
        gone={x for x in live if all(implies(x,t) for t in core)}
        assert m is None or m in gone
        cl([-t for t in core])
        live-=gone
        proofs[len(core)]+=1
    if monotonic()-last>40:
        print("new excluded masks",196-len(live),"remaining by weight",
              sorted(Counter(x.bit_count() for x in live).items()),
              "conflicts",S.accum_stats()['conflicts'],flush=True)
        last=monotonic()
print("RESULT: cuts 1/39 excluded masks",4096-len(live),"/4096",
      "new exclusions",196-len(live),"found",found,
      "remaining exact masks",sorted(live),flush=True)
S.delete()
```
