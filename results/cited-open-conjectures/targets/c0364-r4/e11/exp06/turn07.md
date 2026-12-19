```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
import itertools as it, math, time
from functools import lru_cache, reduce
from fractions import Fraction
from collections import Counter
import networkx as nx
import numpy as np
from scipy.optimize import linprog

hist = [
 (47541556,57021,210256,1797330,122883,434199),
 (244303296,344613,740326,6700621,807708,1579336),
 (1035686989,1537017,2160984,21209517,3804924,4811264),
 (3777445420,5471117,5559702,59188959,14222789,12826592)]
tested,s1l,s1t,mixed,s3l,s3t=map(sum,zip(*hist))
print("skew totals: tested, H1=3, linear, triangular, mixed",
      tested,s1l+s1t+mixed+s3l+s3t,s1l+s3l,s1t+mixed+s3t,mixed,flush=True)

# Extend an explicit mixed seed in every sum of admissible width-one
# directions, keeping track of which inequalities survive in the limit.
P=((1,1,6,3),(1,1,1)); Q=((1,5,2,5),(1,2,1)); D=6
I=np.eye(14,dtype=np.int64)
x,y,z,a,b,c=I[:6]; r=I[6:10]; o=I[10:13]; d=I[13]; O=0*x
S=np.array([[O,O,O,O],[r[0],O,O,O],[x,sum(r[:2])-x,O,O],
            [y,z,sum(r[:3])-y-z,O],[a,b,c,sum(r)-a-b-c]])
V=np.diff(S,axis=0)
eq=[*V.reshape(-1,14),*(S[:-1,:3]-S[1:,1:]).reshape(-1,14),d-a]
for i in range(3):
    for j in range(4):
        eq.append(r[i+1]-o[i]+V[i,:j].sum(0)-V[i+1,:j+1].sum(0))
E=np.array(sorted({tuple(e) for e in eq if np.any(e[:6])}))
L=np.zeros((len(E),9),dtype=np.int64); R=L.copy()
L[:,:3]=R[:,3:6]=E[:,:3]; L[:,6:]=E[:,3:6]
R[:,6:]=E[:,3:6]@np.array([[1,1,1],[0,0,-1],[0,-1,0]])
N=np.vstack((L,R))
def mask(v):
    return sum(1<<int(i) for i in np.flatnonzero(v))

@lru_cache(maxsize=16384)
def block(B,d):
    r,o=B; ans={}
    def rec(i,old,prior,coord):
        if i==4:
            ans.setdefault(old,[]).append(coord)
            return
        for tail in it.product(*(range(old[j-1]-old[j]+1) for j in (1,2,3))):
            a=r[i]-sum(tail)
            if a<0 or a+old[0]>d: continue
            row=(a,)+tail
            if any(sum(row[:j+1])>r[i]-o[i-1]+sum(prior[:j]) for j in range(4)):
                continue
            new=tuple(u+v for u,v in zip(row,old))
            rec(i+1,new,row,coord+(new[:i] if i<3 else ()))
    rec(1,(r[0],0,0,0),(r[0],0,0,0),())
    return ans

def glued(p,q,d,full=False):
    left=block(p,d); right=block(q,d); ans=[]
    for e,L in left.items():
        f=tuple(d-x for x in e[::-1])
        for x,y in it.product(L,right.get(f,())):
            ans.append(x+y+e[:3])
            if not full and len(ans)==4: return 4
    return ans if full else len(ans)

def slack(v,p,q,d):
    e=v[6:]+(sum(p[0])-sum(v[6:]),)
    f=tuple(d-x for x in e[::-1])
    return np.r_[E@np.array(v[:3]+e[:3]+p[0]+p[1]+(d,)),
                 E@np.array(v[3:6]+f[:3]+q[0]+q[1]+(d,))]

def add(p,q):
    return tuple(tuple(x+y for x,y in zip(u,v)) for u,v in zip(p,q))
def scale(p,m):
    return tuple(tuple(x*m for x in t) for t in p)
def boundary(p):
    r,o=p; a=[0]*4
    for i in (2,1,0): a[i]=a[i+1]+r[i+1]-o[i]
    return a,[x+y for x,y in zip(r,a)]

A,C=boundary(P); B,F=boundary(Q)
print("seed partitions:",[v+F[0] for v in A]+B,(D,)*4,[v+F[0] for v in C]+F)
pts=glued(P,Q,D,True); assert len(pts)==3
V=np.array(pts)
s=np.array([slack(v,P,Q,D) for v in pts]); assert s.min()>=0
assert np.array_equal(s-s[0],(V-V[0])@N.T)
u,v=V[1:]-V[:1]
assert reduce(math.gcd,(int(u[i]*v[j]-u[j]*v[i]) for i,j in it.combinations(range(9),2)))==1
common=mask(np.all(s==0,axis=0))
edges=[mask((s[i]>0)&(s[(i+1)%3]==0)&(s[(i+2)%3]==0)) for i in range(3)]
print("seed lattice vertices (xP,yP,zP,xQ,yQ,zQ,eta1,eta2,eta3):",pts,flush=True)

def rank(a):
    a=[list(map(int,row)) for row in a]; k=0
    for j in range(9):
        pivot=next((i for i in range(k,len(a)) if a[i][j]),None)
        if pivot is None: continue
        a[k],a[pivot]=a[pivot],a[k]
        for i in range(k+1,len(a)):
            t=a[i][j]
            if t:
                z=[a[k][j]*x-t*y for x,y in zip(a[i],a[k])]
                g=reduce(math.gcd,z) or 1
                a[i]=[x//g for x in z]
        k+=1
    return k

@lru_cache(None)
def confined(keep):
    if any(not (keep&e) for e in edges): return False
    a=N[[i for i in range(len(N)) if (keep&common)>>i&1]]
    h=len(a)
    if rank(a)<7: return False
    res=linprog(np.r_[-np.ones(h),np.zeros(h)],A_eq=np.hstack((a.T,a.T)),
                b_eq=np.zeros(9),bounds=[(0,1)]*h+[(0,None)]*h,method="highs")
    assert res.success
    q=[Fraction(float(x)).limit_denominator(100000) for x in res.x[:h]+res.x[h:]]
    den=math.lcm(*(x.denominator for x in q)); q=[int(x*den) for x in q]
    assert min(q)>=0 and all(sum(x*int(y) for x,y in zip(q,col))==0 for col in a.T)
    return rank([row for t,row in zip(q,a) if t])==7

ALL=(1<<len(N))-1
assert confined(ALL)
gen=[]; kept=[]
for w in it.product((0,1),repeat=8):
    if sum(w)!=4: continue
    for o in it.product(*(range(1+min(w[i:i+2])) for i in (0,1,2,4,5,6))):
        p,q=(w[:4],o[:3]),(w[4:],o[3:])
        (v,)=glued(p,q,1,True)
        t=slack(v,p,q,1); assert t.min()>=0
        gen.append((p,q,mask(t==0)))
        if glued(add(P,p),add(Q,q),D+1)==3: kept.append(len(gen)-1)
G=nx.Graph(); G.add_nodes_from(kept)
for i,j in it.combinations(kept,2):
    p,q,_=gen[i]; r,o,_=gen[j]
    if glued(add(P,add(p,r)),add(Q,add(q,o)),D+2)==3: G.add_edge(i,j)
cliques=list(nx.find_cliques(G))
print("width-one directions, single survivors, compatible distinct pairs, maximal cliques:",
      len(gen),len(kept),len(G.edges),len(cliques),flush=True)
closed=[]; open_=[]
for C in cliques:
    (closed if confined(reduce(int.__and__,(gen[i][2] for i in C),ALL)) else open_).append(C)
print("maximal support sizes certified for unrestricted multiplicities:",sorted(map(len,closed)))
print("unresolved maximal support sizes:",sorted(map(len,open_)),flush=True)
# Inclusion-exclusion, aggregated by intersections of maximal supports.
def union_size(family):
    coeff={}
    for c in family:
        m=sum(1<<i for i in c); delta=Counter({m:1})
        for k,t in coeff.items(): delta[k&m]-=t
        for k,t in delta.items(): coeff[k]=coeff.get(k,0)+t
        coeff={k:t for k,t in coeff.items() if t}
    return sum(t*(1<<k.bit_count()) for k,t in coeff.items())
print("compatible supports, supports certified at all multiplicities:",
      union_size(cliques),union_size(closed),flush=True)
p=((0,0,1,1),(0,0,0)); q=((0,1,0,1),(0,0,0))
i=next(i for i,(l,r,t) in enumerate(gen) if (l,r)==(p,q))
print("d>=6 ray retains exactly the translated unimodular triangle:",confined(gen[i][2]))
for m in (1,2,3):
    Z=glued(scale(P,m),scale(Q,m),m*D,True)
    ch=Counter(v[6:]+(m*sum(P[0])-sum(v[6:]),) for v in Z)
    assert len(Z)==math.comb(m+2,2)
    print("seed scale, exact weighted labels:",m,sorted(ch.items()),flush=True)
```
