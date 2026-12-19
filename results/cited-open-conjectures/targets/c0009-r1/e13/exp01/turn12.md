```python
from functools import lru_cache
from collections import Counter
import time
from pysat.solvers import Solver

# Project the labels onto the two ends and an ordered interior pivot Q.
# Keep the entire incidence matrix of the endpoint masks at Q, not
# just the sizes of reachable sets. Each anchor's two endpoint sets
# can be enlarged to a maximal red rectangle of the closing matrix:
# this preserves closing blue edges and only relaxes positive reach
# requirements. Pivot order is retained on BOTH sides.
class CNF:
    def __init__(self):
        self.n=1
        self.cl=[[1]]
    def var(self):
        self.n+=1
        return self.n
    def add(self,*c):
        if 1 not in c:self.cl.append([v for v in c if v!=-1])
    def gate(self,x,y,z):
        if x==1 or y==z==1:return 1
        if y==-1 or z==-1 or x in (y,z) or y==-z:return x
        if x==-1 and y==1:return z
        if x==-1 and (z==1 or y==z):return y
        t=self.var()
        self.add(-x,t);self.add(-y,-z,t);self.add(-t,x,y);self.add(-t,x,z)
        return t

@lru_cache(None)
def members(n):
    return [tuple(i for i in range(n) if m>>i&1) for m in range(1<<n)]

@lru_cache(None)
def tau(k,n,I,p):
    # With p>0, a red crossing prefix ends at min(I), and can
    # continue using the red rectangle I times a set of t tracks.
    # Return the minimum sufficient t. All end offsets are outside-in.
    if not I:return k+2
    t=max(0,k+1-p-len(I))
    for s,y in enumerate(I,1):
        tail=n-1-y
        if p+2*s-1+tail>k:t=min(t,s-1)
        if p==0 and 2*s+tail>k:t=min(t,s)
    return t

def build(k,d):
    l,dl,dq,dr,r=d
    L,R,W=k-l,k-r,k-dq
    f=CNF()
    mat=lambda m,n:[[f.var() for _ in range(n)] for _ in range(m)]
    Z=mat(L,R)
    X,Y=mat(L,W),mat(R,W)
    @lru_cache(None)
    def pref(i,j,s,right):
        if not s:return 1
        if min(i,j)<0:return -1
        if right:return f.gate(pref(i-1,j,s,1),-Z[i][j],pref(i,j-1,s-1,0))
        return f.gate(pref(i,j-1,s,0),-Z[i][j],pref(i-1,j,s-1,1))
    P=[[pref(i,R-1,s,0) for s in range(k+1)] for i in range(L)]
    Q=[[pref(L-1,j,s,1) for s in range(k+1)] for j in range(R)]
    for V in (P,Q):
        for i,row in enumerate(V):f.add(-row[k-len(V)+1+i])
    for i in range(L):
        for j in range(R):
            common=[f.gate(-1,x,y) for x,y in zip(X[i],Y[j])]
            for t in common:f.add(-Z[i][j],-t)
            f.add(Z[i][j],*common)
    for B,C,M in ((X,Y,Z),(Y,X,list(zip(*Z)))):
        for t in range(W):
            for i,zrow in enumerate(M):
                f.add(B[i][t],*(f.gate(-1,z,row[t]) for z,row in zip(zrow,C)))
    # Reverse Q when viewed as the right side of the left gap.
    return f,[(L,k-dl,[row[::-1] for row in X],P),
              (R,k-dr,Y,Q)],W

@lru_cache(None)
def minimal(k,n,limit):
    M=members(n)
    out=[]
    for m,I in enumerate(M[1:],1):
        if tau(k,n,I,0)>limit:continue
        if all(tau(k,n,M[m^(1<<j)],0)>limit for j in I):out.append(I)
    return out

def check(k,d,seconds):
    f,sides,w=build(k,d)
    def clause(side,I,J,p):
        n,h,B,P=sides[side]
        return tuple(sorted([B[i][j] for i in I for j in J]+([-P[I[0]][p]] if p else [])))
    seen=set()
    # If no vertex of I reaches a vertex of J, each of h disjoint
    # transversals of the strict interior of this gap is all-red to I
    # at its first end, or all-red to J at its last end. Consequently
    # tau(I)+tau(J)<=h+1 is impossible. The gap always has >=1 layer.
    for side,(n,h,B,P) in enumerate(sides):
        for I in members(n)[1:]:
            if len(I)>3:continue
            last=k+2
            for p in range(k-n+I[0]+1):
                t=tau(k,n,I,p)
                if t>=last:continue
                last=t
                for J in minimal(k,w,h+1-t):
                    if len(I)*len(J)<=8:seen.add(clause(side,I,J,p))
    f.cl.extend(seen)
    start=time.monotonic(); models=0; extra=0
    with Solver(name='cadical195',bootstrap_with=f.cl) as sol:
        while time.monotonic()-start<seconds:
            sol.conf_budget(6000)
            res=sol.solve_limited()
            if res is None:continue
            if res is False:return 'excluded',models,extra
            model={v for v in sol.get_model() if v>0}
            cuts=set()
            for side,(n,h,B,P) in enumerate(sides):
                endsets=members(n); anchors=members(w)
                pre=[max(s for s,z in enumerate(row) if z in model) for row in P]
                missing=[sum(1<<j for j,z in enumerate(row) if z not in model) for row in B]
                common=[(1<<w)-1]*(1<<n)
                for m,I in enumerate(endsets[1:],1):
                    bit=m&-m
                    z=common[m]=common[m-bit]&missing[bit.bit_length()-1]
                    if not z:continue
                    J=anchors[z]; lim=h+1-tau(k,w,J,0)
                    x=I[0]
                    if tau(k,n,I,pre[x])>lim:continue
                    p=next(p for p in range(pre[x]+1) if tau(k,n,I,p)<=lim)
                    S=I
                    for y in I:
                        if p and y==x:continue
                        T=tuple(v for v in S if v!=y)
                        if T and tau(k,n,T,p)<=lim:S=T
                    lim2=h+1-tau(k,n,S,p)
                    T=J
                    for y in J:
                        H=tuple(v for v in T if v!=y)
                        if H and tau(k,w,H,0)<=lim2:T=H
                    cuts.add(clause(side,S,T,p))
            if not cuts:return 'pivot relaxation SAT',models,extra
            assert not (cuts & seen)
            for c in sorted(cuts):sol.add_clause(c)
            seen.update(cuts);extra+=len(cuts);models+=1
    return 'unknown',models,extra

def profiles(b):
    def rec(n,t):
        if n==1:yield (t,);return
        for x in range(t+1):
            for z in rec(n-1,t-x):yield (x,)+z
    for z in rec(b,4):
        d=(z[0]+1,)+z[1:-1]+(z[-1]+1,)
        if d<=d[::-1]:yield d

def keys(d):
    for q in range(2,len(d)-2):
        p=(d[0],sum(d[1:q]),d[q],sum(d[q+1:-1]),d[-1])
        yield min(p,p[::-1])

old={(1,0,4,0,1),(1,0,2,0,3),(1,0,1,0,4),(1,0,1,1,3),
     (1,0,1,3,1),(1,0,0,0,5),(1,0,0,1,4),(1,0,0,2,3),
     (1,0,0,3,2),(1,0,0,4,1),(1,1,0,0,4),(2,0,0,0,4),
     (1,0,2,2,1),(1,0,3,0,2),(1,0,3,1,1)}
def outer(d):
    p=d[0],d[1],sum(d[2:-2]),d[-2],d[-1]
    return min(p,p[::-1])

start=time.monotonic()
for k in (11,12):
    previous=old|({(3,0,0,0,3)} if k==11 else set())
    ds=[d for b in (5,6,7) for d in profiles(b) if outer(d) not in previous]
    freq=Counter(p for d in ds for p in set(keys(d)))
    excluded=set();ctr=Counter()
    for p,_ in freq.most_common():
        if time.monotonic()-start>127*(k-10):break
        res,m,c=check(k,p,2.7)
        ctr[res]+=1
        if res=='excluded':excluded.add(p)
    print("k",k,"pivot summary",dict(ctr),"excluded pivot keys",sorted(excluded),flush=True)
    for b in (5,6,7):
        fresh=[d for d in ds if len(d)==b and excluded.intersection(keys(d))]
        print("k,b",k,b,"new exclusions",len(fresh),"b=5 list",fresh if b==5 else "-",
              "remaining after outer and pivot tests",sum(len(d)==b for d in ds)-len(fresh),
              flush=True)
print("elapsed",round(time.monotonic()-start,1))
```
