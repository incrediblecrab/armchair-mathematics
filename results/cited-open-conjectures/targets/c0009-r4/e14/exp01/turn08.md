```python
from itertools import combinations
from functools import cache
from time import monotonic
from random import Random
from collections import Counter
from pysat.solvers import Solver

start = monotonic()
rng = Random(840718)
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
star = sorted(t for t in red if 0 in E[t-1])
mid = {T[i][j] for i,j in combinations(range(8,32),2)}
assert len(star)==12 and len(B)==507 and len(mid&B)==120
assert {T[39-i][39-j] for i,j in E if T[i][j] in B}==B
o = list(range(1,40))+[0]
F = [[T[u][v] for v in o] for u in o]

S=Solver(name="cadical195")
cl=S.add_clause
top=780
def new():
    global top
    top+=1
    return top

def merge(a,b,cap):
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
def total(xs,cap):
    if len(xs)==1: return [0,xs[0]]
    m=len(xs)//2
    return merge(total(xs[:m],cap),total(xs[m:],cap),cap)

am=total(sorted(red&mid),19)
ax=total(sorted(red-mid-set(star)),19)
outside=merge(am,ax,19)
A=merge(total(star,13),outside,19)
dm=total([-t for t in sorted(B&mid)],30)
D=merge(dm,total([-t for t in sorted(B-mid)],30),30)
cl([-A[19]]); cl([-D[30]])
for k in range(12,30): cl([-D[k],A[k-11]])
for k in range(1,13): cl([-dm[k],am[k]])
# Previous exact middle-count exclusions for this cut at cap 18.
cl([am[2]]); cl([-am[12]])
cl([T[i][j] for i,j in combinations(Q,2)])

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

# Rank a blue neighbor by the longest forward blue path ending there
# around its anchor. Ranks are 1..3. An entire NONINCREASING rank
# subsequence, not just a single rank class, forms a red clique.
# Forbid ten such neighbors using a three-row subsequence DP.
for z in V:
    cyc=[(z+i)%40 for i in range(1,40)]
    ranks={v:[new() for _ in range(3)] for v in cyc}
    for v in cyc:
        rr=ranks[v]
        e=T[z][v]
        cl([-e,*rr])
        for a in rr: cl([-a,e])
        for a,b in combinations(rr,2): cl([-a,-b])
    for u,v in combinations(cyc,2):
        e=T[u][v]
        cl([-e,-T[z][u],-ranks[v][0]])
        cl([-e,-ranks[u][2],-T[z][v]])
        cl([-e,-ranks[u][1],-ranks[v][1]])
    prev=[[],[],[]]
    for j,v in enumerate(cyc):
        cur=[[new() for _ in range(min(9,j+1))] for r in range(3)]
        for r in range(3):
            lit=ranks[v][r]
            cl([-lit,cur[r][0]])
            for k,old in enumerate(prev[r]):
                cl([-old,cur[r][k]])
                if k==8: cl([-lit,-old])
                else: cl([-lit,-old,cur[r][k+1]])
            if r:
                for a,b in zip(cur[r],cur[r-1]): cl([-a,b])
        prev=cur

@cache
def tails(i,j,k,s,budget):
    budget-=int(F[i][j] in B)
    if budget<0: return 0
    if k==2: return 1
    if not s:
        return sum(tails(h,j,k-1,1,budget) for h in range(i+1,j-k+3))
    return sum(tails(i,h,k-1,0,budget) for h in range(i+k-2,j))
@cache
def opts(i,j,k,s,budget):
    budget-=int(F[i][j] in B)
    states=(((h,j,k-1,1,budget) for h in range(i+1,j-k+3)) if not s else
            ((i,h,k-1,0,budget) for h in range(i+k-2,j)))
    return tuple((st,tails(*st)) for st in states if tails(*st))
def emit(st,p):
    i,j,k,_,_=st
    p=p+(F[i][j],)
    if k==2: cl(list(p))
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
    if 0<w<=150: emit(st,())
    elif w>150:
        for p in {sample(st) for _ in range(140)}: cl(list(p))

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
S.set_phases([t if t in B else -t for t in range(1,781)])
print("cut 1 and mirror 39; star bits correspond to vertices",
      [E[t-1][1] for t in star],"setup vars,clauses,seconds",
      top,S.nof_clauses(),round(monotonic()-start,1),flush=True)

# Cover all 4096 masks by verified assumption cores. A core using the
# outside budget holds for every mask with at least as many active bits.
ix={t:i for i,t in enumerate(star)}
live=set(range(4096))
tries=Counter()
proofs=Counter()
found=False
last=monotonic()
while live and not found and monotonic()-start<275:
    # First seek broad positive-only cores; then specify exact masks.
    serial=sum(tries.values())
    if serial%47==0:
        ass=[]
        mask=None
    else:
        pool=rng.sample(sorted(live),min(len(live),100))
        mask=min(pool,key=lambda m:(tries[m],abs(m.bit_count()-(3 if serial%3 else 7)),rng.random()))
        h=mask.bit_count()
        pos=[t for i,t in enumerate(star) if mask>>i&1]
        neg=[-t for i,t in enumerate(star) if not(mask>>i&1)]
        rng.shuffle(pos); rng.shuffle(neg)
        ass=pos+[-outside[19-h]]+(neg if tries[mask] or serial%4!=0 else [])
    tries[mask]+=1
    S.conf_budget(min(11000,350+190*(tries[mask]-1)+(500 if mask is None else 0)))
    ans=S.solve_limited(assumptions=ass)
    if ans is True:
        blue={v for v in S.get_model() if 1<=v<=780}
        a,d=len(blue-B),len(B-blue)
        counts,edges=cert(blue)
        assert counts==(0,0,0) and a<=18 and d<=a+11
        print("CERTIFIED COUNTEREXAMPLE cut,A,D,(I,R,C)",1,a,d,counts,
              "RELABELED BLUE EDGES",edges,flush=True)
        found=True
    elif ans is False:
        core=set(S.get_core() or [])
        assert core<=set(ass)
        cl([-t for t in core])
        on=sum(1<<ix[t] for t in core if t in ix)
        off=sum(1<<ix[-t] for t in core if -t in ix)
        k=mask.bit_count() if mask is not None and -outside[19-mask.bit_count()] in core else 0
        gone={m for m in live if m&on==on and not(m&off) and m.bit_count()>=k}
        assert mask is None or mask in gone
        live-=gone
        proofs[len(core)]+=1
    if monotonic()-last>35:
        print("excluded star masks",4096-len(live),"core histogram",sorted(proofs.items()),
              "elapsed",round(monotonic()-start,1),flush=True)
        last=monotonic()
print("RESULT: cuts 1/39, excluded cap-18 star masks",4096-len(live),"/4096",
      "live by Hamming weight",sorted(Counter(m.bit_count() for m in live).items()),
      "proof cores",sum(proofs.values()),"found",found,flush=True)
if len(live)<=250: print("remaining exact star masks",sorted(live),flush=True)
S.delete()
```
