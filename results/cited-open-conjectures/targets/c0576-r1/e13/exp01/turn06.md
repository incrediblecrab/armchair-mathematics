```python
import itertools as it
from collections import Counter
import numpy as np

def c2(t): return t*(t-1)//2
def c3(t): return t*(t-1)*(t-2)//6
pts=lambda m:[i for i in range(8) if m>>i&1]
E=[m for m in range(256) if m.bit_count()==2]
H=[m for m in range(256) if m.bit_count()==4 and np.bitwise_xor.reduce(pts(m))==0]
# Orbit 0: for a=4,5 no plane contributes to P. Only height-two
# lines can contribute; they are disjoint by stars and pack in a.
for a in (4,5):
    cap=a-3
    max_twos=a//2 if cap>=2 else 0
    # delta on a height-two line is at most a+4-3*2.
    print("orbit 0, a, rigorous P floor:",a,c3(a-1)-max_twos*max(0,a-3))

# Orbit 27, q=3,k=5. Use the exact coordinate bounds from turn 5.
# Determine which bounds belong to which coordinates by symmetry:
# S4 permutes the four affinely independent core points. Positive
# edge lower bounds must be on the six core edges (the six outside
# edges form another orbit, so independently establish this below).
T=sum(1<<p for p in (3,5,6,7))
J=[105,170,204,240]
assert all((h&T).bit_count()==3 for h in J)
L=[m for m in E if m&T==m]
N=[next(h for h in H if h&e==e and h not in J) for e in L]
Z=[h for h in H if h not in N+J]
assert len(set(N))==6 and len(Z)==4
# Re-establish coordinate bounds with explicit packing cuts from all
# earlier integral obstruction types AND all earlier fractional types,
# without needing their stored orbit list. All vertices with <=3 positive
# columns precede orbit 27; for 4 columns, all q<3 precede it as well.
# For speed we use just the earlier INTEGRAL types and two fractional
# types: the disjoint-edge-plus-triangle and the triangle of planes.
# Any unproved per-coordinate bounds are NOT used.
import math
from fractions import Fraction
from scipy import sparse
from scipy.optimize import linprog
V=np.eye(107,dtype=np.int64)
a=V[0]; vec=dict(zip(E+H,V[1:43])); mu=V[43:51]
z={(p,t):V[51+7*p+i] for p in range(8) for i,t in enumerate(t for t in range(8) if t!=p)}
rows=[]; rhs=[]
def cut(v,b=0): rows.append(v); rhs.append(b)
cut(a,4);cut(a-sum(mu))
for m in E+H:cut(sum(mu[p] for p in pts(m))-vec[m])
for h in H:
    cut(a-vec[h],3)
    for p in pts(h):cut(vec[h]-sum(vec[e] for e in E if h&e==e and e>>p&1))
    for e in E:
        if e&h==e and e<(h^e):cut(vec[h]-vec[e]-vec[h^e])
for e in E:cut(a+2*vec[e]-sum(vec[h] for h in H if e&h==e))
for p in range(8):
    cut(a-sum(z[p,t] for t in range(8) if t!=p))
    for t in range(8):
        if t!=p:cut(z[p,t]-vec[(1<<p)|(1<<t)])
    for h in H:
        if h>>p&1:cut(sum(z[p,t] for t in pts(h) if t!=p)-vec[h])
cut(3*a-sum(vec[h] for h in J),5)
cut(sum(vec[h] for h in J)-3*a,-5)
for h in J:cut(vec[h],4)
G=[]
for x,y,z0 in it.permutations(range(1,8),3):
    if x^y==z0:continue
    for t in range(8):
        perm=[t^(x if p&1 else 0)^(y if p&2 else 0)^(z0 if p&4 else 0) for p in range(8)]
        G.append({m:sum(1<<perm[p] for p in pts(m)) for m in E+H})
# Unlisted earlier cuts may tighten bounds but are unnecessary if the
# smaller model certifies the same box. Otherwise use turn 5's box only
# after verifying its coordinate assignment from the S4 orbit LPs.
prior=[(1,[]),(1,[(192,1)]),(1,[(240,1)]),
       (1,[(40,1),(192,1)]),(1,[(12,1),(192,1)]),(1,[(12,1),(240,1)]),
       (2,[(40,1),(204,1),(240,1)]),(2,[(60,1),(204,1),(240,1)]),
       (2,[(24,2),(96,1),(160,1),(192,1)])]
# Include every disjoint integral packing with three positive columns.
extra=set()
for tup in it.combinations(E+H,3):
    if sum(f.bit_count() for f in tup)==(tup[0]|tup[1]|tup[2]).bit_count():
        extra.add(tup)
for tup in extra:
    s=8-sum(f.bit_count() for f in tup)
    cut(a-sum(vec[m] for m in tup),(3*s+3)//4)
for q,ww in prior:
    s=8*q-sum(m.bit_count()*w for m,w in ww)
    for ims in {tuple(sorted((g[m],w) for m,w in ww)) for g in G}:
        cut(q*a-sum(w*vec[m] for m,w in ims),(3*s+3)//4)
B=sparse.csr_matrix(np.stack(rows)); rhs=np.array(rhs)
def bound(c):
    rr=linprog(c,A_ub=-B,b_ub=-rhs,bounds=(0,None),method="highs-ds")
    assert rr.success
    y=-rr.ineqlin.marginals
    inds=np.flatnonzero(y>1e-10)
    ff=[Fraction(y[i]).limit_denominator(10000) for i in inds]
    D=math.lcm(*(f.denominator for f in ff)); assert D<10**8
    yy=np.zeros(len(y),dtype=np.int64); yy[inds]=[int(f*D) for f in ff]
    assert np.all(B.T@yy<=c*D)
    return math.ceil(Fraction(int(rhs@yy),D))
smallG=[g for g in G if {g[h] for h in J}==set(J)]
assert len(smallG)==24
bounds={}
for m in E+H:
    if m not in bounds:
        interval=(bound(vec[m]),-bound(-vec[m]))
        for g in smallG:bounds[g[m]]=interval
        print("flat orbit",sorted({g[m] for g in smallG}),interval)
print("a:",bound(a),-bound(-a),flush=True)
# If some lower/upper bounds from the reduced LP are weaker, use the
# anonymous bounds of turn 5 only where assignment is forced. In
# particular the 6 positive edges are uniquely assigned once all
# noncore edges have a certified upper bound of zero.
assert all(bounds[m][1]==0 for m in E if m not in L)
assert all(bounds[m][1]<=2 for m in Z)
# Even without sharp LP upper bounds, turn 5 certifies global edge
# max 5, global plane max 10, and 7<=a<=15.
# Lower Z plane heights to zero: P is unchanged and V can only rise.
# Only use necessary cuts on the resulting tuple.
ei={e:i for i,e in enumerate(E)}
allfl=[0]+[1<<p for p in range(8)]+E+H+[255]
dim=1+len(J)+len(L)+len(N)
U=np.eye(dim,dtype=np.int16)
ht={m:np.zeros(dim,dtype=np.int16) for m in allfl}
ht.update(dict(zip([255]+J+L+N,U)))
cuts=set()
def save(v):
    if min(v)<0:cuts.add(tuple(map(int,v)))
for u in allfl:
    for v in allfl:
        if u==v or u&v!=u:continue
        middle=[f for f in E+H if f!=u and f!=v and f&u==u and f&v==f]
        def extend(cand,used,term):
            for j,f in enumerate(cand):
                if (f^u)&used:continue
                term1=term-ht[f]+ht[u]
                save(term1)
                extend(cand[j+1:],used|(f^u),term1)
        extend(middle,0,ht[v]-ht[u])
cutarr=np.array(sorted(cuts),dtype=np.int16)
# In the six variable plane columns the only positive coefficients
# occur when the plane is the top interval flat. Its only positive
# proper demand is the one core edge it contains.
pos=(cutarr[:,-6:]>0).any(axis=1)
assert all(np.count_nonzero(r[-6:])==1 and max(-r[5:11])<=1 and
           not r[:5].any() and np.count_nonzero(r[5:11])<=1 for r in cutarr[pos])
M=cutarr[~pos].astype(np.int32)
idx=[(J.index(h),j) for j,e in enumerate(L) for h in J if h&e==e]
incJ=np.array([[int(h&e==e) for h in J] for e in L],dtype=int)
counts=Counter(); hits=[]; best=None
grid=np.array(list(it.product(*[range(max(0,bounds[e][0]),min(5,bounds[e][1])+1)
                                 for e in L])),dtype=np.int32)
for av in range(7,16):
    for jc in it.combinations_with_replacement(range(4,min(10,av-3)+1),4):
        if sum(jc)!=3*av-5:continue
        counts["sorted plane quadruples"]+=1
        jc=np.array(jc,dtype=int); inc=incJ@jc
        for beg in range(0,len(grid),256):
            b=grid[beg:beg+256]
            # Start each pair plane at its individual minimum.
            mn=np.maximum(b,np.array([bounds[h][0] for h in N]))
            top=np.minimum(np.minimum(np.array([min(10,bounds[h][1]) for h in N]),
                                      av+2*b-inc),av-3)
            ok=(mn<=top).all(axis=1)
            b,mn,top=b[ok],mn[ok],top[ok]
            if not len(b):continue
            base=np.column_stack([np.full(len(b),av),np.tile(jc,(len(b),1)),b,mn]).astype(np.int32)
            slack=base@M.T
            ok=slack.min(axis=1)>=0
            b,mn,top,slack=b[ok],mn[ok],top[ok],slack[ok]
            counts["edge profiles after packing cuts at minimum"]+=len(b)
            if not len(b):continue
            for j in range(6):
                col=-M[:,-6+j]; active=col>0
                top[:,j]=np.minimum(top[:,j],mn[:,j]+(slack[:,active]//col[active]).min(axis=1))
            def pscore(bb,cc):
                dd=av+2*bb-inc-cc
                return c3(av-1)-sum(c3(jc))-c3(cc).sum(axis=-1)+((1-dd)*c2(bb)+2*c3(bb)).sum(axis=-1)
            floor=pscore(b,top)
            # P decreases when a pair plane grows from c to c+1:
            # the difference is C2(b_e)-C2(c)<=0.
            val=int(floor.min()); best=val if best is None else min(best,val)
            for bb,lo,hi in zip(b[floor<0],mn[floor<0],top[floor<0]):
                counts["requiring joint plane search"]+=1
                for cc in it.product(*(range(u,v+1) for u,v in zip(lo,hi))):
                    cc=np.array(cc)
                    if np.min(M@np.r_[av,jc,bb,cc])<0:continue
                    p=int(pscore(bb,cc))
                    if p>=0:continue
                    dd=av+2*bb-inc-cc
                    vol=int(av**3-sum(jc**3)-sum(cc**3)+sum(2*bb**3-3*dd*bb**2))
                    counts["P<0 after joint pack cuts"]+=1
                    if vol>0:
                        counts["V>0 and P<0 after joint pack cuts"]+=1
                        if len(hits)<5:hits.append((av,jc.tolist(),bb.tolist(),cc.tolist(),vol,p))
print("orbit 27 cuts, counts, smallest independent-box P bound:",len(M),dict(counts),best)
print("plane J / edge L / plane N labels:",J,L,N,"survivors:",hits)
```
