```python
from math import isqrt
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
from time import monotonic
import networkx as nx

# Resolve the last rank-103 bucket from its printed integer certificate.
# For each surviving profile, first relax the minimum-cost f-factor to
# arbitrary stub pairings. Pairing opposite sorted stubs minimizes W by
# rearrangement; this gives a profile-specific certified lower bound.
k = 103
D = g = 16
K, J, T, U, M = 204, 1224, 10000, 10**8, 10**6
z = [0,0,0,790996,0,1717719,2071868,-2370469,-3192238,-2686513,
     -1822450,-739230,-304450,455547,977410,1299388,1823215]
comp, cutR, cutH7, cutH8, cutH15 = 499675,132007,34778,68835,7526
delta = M-comp-cutR-cutH7-cutH8-cutH15
@lru_cache(None)
def root(q,d): return isqrt(q*q//d)
def rebate(i,j,t):
    if i>=t: return 2*U//(i+1)+2*U//(j+1)
    return U//i if j>=t else 0
for i in range(3,D+1):
    for j in range(i,D+1):
        sq = (root(T,i)+1-root(T,j))**2 if i!=j else 0
        cr = (cutR+cutH7)*rebate(i,j,7)+cutH8*rebate(i,j,8)+cutH15*rebate(i,j,15)
        assert z[i]+z[j]>=sq-cr//M

def score(t):
    c,b,a=t
    s,d=c-2,c+b
    wJ=J*a//(a+1) if a<3 else J+6*(a-3)*s
    non=(c-a)*(root(T,2)+1-root(T,d))**2+b*(T-root(T,d))**2
    r2=a*(U//d)+2*((c-a)*root(U,2*d)+b*root(U,d))
    component=2*U-U*wJ//J-r2
    cap=U+(c-a)*(U//2)-r2
    v=delta*non+comp*component+cutR*(cap+2*U*(d>=7))
    v+=sum(w*(non+2*U*(d>=j)) for j,w in ((7,cutH7),(8,cutH8),(15,cutH15)))
    return (v+M-1)//M+a*z[d]
target=(U//M)*(delta*D+comp+2*(cutH7+cutH8+cutH15))
center=(16,0,16)
S=K-center[0]+2
rows=[(c,b,a) for c in range(2,D+1) for b in (0,1)
      if 3<=c+b<=D for a in range(c+1)]
zero=[(score(t),t) for t in rows if t[0]==2]
assert all(v<0 for v,t in zero)
items=sorted([(t[0]-2,score(t),t) for t in rows if t[0]>2],
             key=lambda x:-F(x[1],x[0]))
N=len(items)
neg=-10**25
dp=[[neg]*(S+1) for _ in range(N+1)]
dp[-1][0]=0
for i in reversed(range(N)):
    s,v,t=items[i]
    dp[i]=dp[i+1].copy()
    for x in range(s,S+1):
        dp[i][x]=max(dp[i][x],dp[i][x-s]+v)
ceiling=dp[0][S]+score(center)-target
print("unrestricted upper bound with designated center",F(ceiling,U),flush=True)

# Work with multiplicities rather than all labeled vertices.
P=Counter({center:1})
def put(t,n):
    if n: P[t]+=n
def drop(t,n):
    if n:
        P[t]-=n
        if not P[t]: del P[t]
def finish(i,v,par):
    if i==len(zero):
        if not par: yield P
        return
    w,t=zero[i]
    for n in range(1+(v-target-1)//(-w)):
        put(t,n)
        yield from finish(i+1,v+n*w,par^((n*t[2])&1))
        drop(t,n)
def walk(j,x,v,par):
    if v+dp[j][x]<=target: return
    if not x:
        yield from finish(0,v,par)
        return
    while j<N and dp[j+1][x]==dp[j][x]:
        s,w,t=items[j]
        if x>=s and v+w+dp[j][x-s]>target: break
        j+=1
    if j==N: return
    s,w,t=items[j]
    for n in range(x//s+1):
        left=x-n*s
        vv=v+n*w
        if vv+dp[j+1][left]<=target: continue
        put(t,n)
        yield from walk(j+1,left,vv,par^((n*t[2])&1))
        drop(t,n)

Q=10**12
@lru_cache(None)
def stubpair(stubs):
    st=list(stubs)
    i,j=3,D
    w=0
    while i<=j:
        if not st[i]: i+=1; continue
        if not st[j]: j-=1; continue
        if i==j:
            assert not st[i]%2
            w+=(st[i]//2)*root(Q,i*i)
            break
        edges=min(st[i],st[j])
        w+=edges*root(Q,i*j)
        st[i]-=edges
        st[j]-=edges
    return w

start=monotonic()
counts=Counter()
worst=None
pending=[]
done=True
for P in walk(0,S,score(center),0):
    counts["positive even"]+=1
    if counts["positive even"]%1000==0 and monotonic()-start>200:
        done=False
        break
    ds=[a for (c,b,a),n in P.items() for _ in range(n)]
    if not nx.is_graphical(ds,method="eg"): continue
    counts["graphical"]+=1
    h,e=len(ds),sum(ds)//2
    st=[0]*(D+1)
    w=F(0); direct=F(0); non=tail=C=rt=0; pc=F(0)
    for (c,b,a),n in P.items():
        d=c+b
        st[d]+=n*a
        direct+=F(n*a,d)
        w+=n*(F(a,a+1) if a<3 else 1+F((a-3)*(c-2),K))
        pc+=F(n,a+1)
        C+=n*(c-a)
        tail+=n*b
        non+=n*((c-a)*(root(Q,2)+1-root(Q,d))**2+b*(Q-root(Q,d))**2)
        rt+=n*((c-a)*root(Q,2*d)+b*root(Q,d))
    Wlo=stubpair(tuple(st))
    R2=F(2*(Wlo+rt),Q)
    H=max(F(D),k-e+tail+w)
    df=H-direct+F(2*Wlo,Q)-F(non,Q*Q)
    star=R2-min(h-max(0,g-2)+min(C//2,int(pc)-1),2*h-1-w)
    raw=R2-2*((3*(h-1-g)+min(g,2)+1)//2+1)
    val=max(df,star,raw)
    counts["certified" if val>=0 else "needs simple-edge capacities"]+=1
    if worst is None or val<worst[0]: worst=val,sorted(P.items()),df,star,raw
    if val<0 and len(pending)<3: pending.append(sorted(P.items()))
print("complete",done,"counts",dict(counts),"seconds",round(monotonic()-start,2))
if worst: print("least twice-margin lower bound",str(worst[0]),"profile",worst[1],
                "defect, forest star, raw star",*[str(x) for x in worst[2:]])
print("first profiles requiring stronger bounds (not counterexamples)",pending)
```
