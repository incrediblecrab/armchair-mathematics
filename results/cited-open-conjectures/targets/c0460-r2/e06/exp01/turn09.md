```python
from math import isqrt, lcm
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
from time import monotonic
import networkx as nx

# Resolve the single remaining k=71 bucket, retaining the mandatory
# maximum-star center and even direct-degree sum in the integer knapsack.
k,D,g = 71,10,10
K,J,T,U,M = 140,840,10000,10**8,10**6
alpha,beta = 284970,209721
z = [0,0,0,1671372,256009,23832,1191492,2308653,3341749,4287109,5151172]
def floorroot(q,d): return isqrt(q*q//d)
assert all(z[i]+z[j] >= (floorroot(T,i)+1-floorroot(T,j))**2
           for i in range(3,D+1) for j in range(i+1,D+1))
def score(row):
    c,b,a=row
    d,s=c+b,c-2
    wJ=J*a//(a+1) if a<3 else J+6*(a-3)*s
    non=(c-a)*(floorroot(T,2)+1-floorroot(T,d))**2+b*(T-floorroot(T,d))**2
    r2=a*(U//d)+2*((c-a)*floorroot(U,2*d)+b*floorroot(U,d))
    v=(M-alpha-beta)*non+alpha*(2*U-U*wJ//J-r2)+beta*(U+(c-a)*U//2-r2)
    return J*((v+M-1)//M+a*z[d])
rows=[(c,b,a) for c in range(2,D+1) for b in (0,1) if 3<=c+b<=D
      for a in range(c+1)]
zero=[t for t in rows if t[0]==2]
assert all(score(t)<0 for t in zero)
items=sorted([(t[0]-2,score(t),t) for t in rows if t[0]>2],
             key=lambda x:-F(x[1],x[0]))
ctr=(10,0,10)
target=J*(U//M)*((M-alpha-beta)*D+alpha+beta*(g-2))
rem=K-(ctr[0]-2)
neg=-10**25
dp=[[[neg,neg] for _ in range(rem+1)] for _ in range(len(items)+1)]
dp[-1][0][0]=0
for j in reversed(range(len(items))):
    s,v,t=items[j]
    for x in range(rem+1):
        for par in (0,1):
            dp[j][x][par]=max(dp[j+1][x][par],
                               v+dp[j][x-s][par^(t[2]&1)] if x>=s else neg)
# Zero-excess rows can change parity, so only use the unrestricted-parity
# upper bound before enumerating those rows.
best=max(dp[0][rem])+score(ctr)-target
print("unrestricted-parity maximum before graphicality",F(best,J*U),flush=True)
path=[ctr]
def addzeros(j,v,par):
    if j==len(zero):
        if not par: yield tuple(path)
        return
    t=zero[j]
    n=(v-target-1)//(-score(t))
    for i in range(n+1):
        yield from addzeros(j+1,v+i*score(t),par^((i*t[2])&1))
        if i<n: path.append(t)
    if n: del path[-n:]
def walk(j,x,v,par):
    if v+max(dp[j][x])<=target: return
    if not x:
        yield from addzeros(0,v,par)
        return
    if j==len(items): return
    s,w,t=items[j]
    yield from walk(j+1,x,v,par)
    if x>=s:
        path.append(t)
        yield from walk(j,x-s,v+w,par^(t[2]&1))
        path.pop()

Q=10**14
@lru_cache(None)
def low(d): return floorroot(Q,d)
@lru_cache(None)
def radical(d):
    t=max(i for i in range(1,isqrt(d)+1) if d%(i*i)==0)
    return d//(t*t),d//t

@lru_cache(4096)
def minfactor(classes):
    # Exact capacitated edge-table optimization for the f-factor. Each
    # class has constant (a,d). Any feasible simple-pair table can be
    # balanced within classes by moving one neighbor from an excess vertex
    # to a deficient vertex, preserving every cell's edge count.
    a,d,n=zip(*sorted(classes,key=lambda x:(x[2],x[0],x[1])))
    m=len(a)
    radical_pairs=[radical(i*j) for i in d for j in d]
    A=lcm(*(q for s,q in radical_pairs))
    ss=sorted(set(s for s,q in radical_pairs))
    e=sum(x*y for x,y in zip(a,n))//2
    bits=max(1,(A*max(1,e)).bit_length())
    shift={s:bits*i for i,s in enumerate(ss)}
    mask=(1<<bits)-1
    def weight(i,j):
        s,q=radical(d[i]*d[j])
        return low(d[i]*d[j]),(A//q)<<shift[s]
    wt=[[weight(i,j) for j in range(m)] for i in range(m)]
    def less(x,y):
        if y is None: return True
        if abs(x[0]-y[0])>e: return x[0]<y[0]
        if x[1]==y[1]: return False
        co=[((x[1]>>shift[s])&mask)-((y[1]>>shift[s])&mask) for s in ss]
        q=Q
        while True:
            l=u=0
            for s,t in zip(ss,co):
                ll=isqrt(s*q*q); uu=ll+(ll*ll!=s*q*q)
                l+=min(t*ll,t*uu); u+=max(t*ll,t*uu)
            if l>0 or u<0: return u<0
            q*=q
    @lru_cache(None)
    def opt(rem):
        i=m-len(rem)
        if not rem: return (0,0)
        N=sum(n[i+1:])
        bounds=[(max(0,r-n[j]*(N-1)),min(r,n[i]*n[j]))
                for j,r in enumerate(rem[1:],i+1)]
        if any(l>h for l,h in bounds): return None
        lsum,hsum=[0]*(len(bounds)+1),[0]*(len(bounds)+1)
        for t in reversed(range(len(bounds))):
            lsum[t]=lsum[t+1]+bounds[t][0]
            hsum[t]=hsum[t+1]+bounds[t][1]
        r=rem[0]
        win=None
        rr=list(rem[1:])
        def fill(t,left,value,sig):
            nonlocal win
            if t==len(bounds):
                assert left==0
                sub=opt(tuple(rr))
                if sub is not None:
                    cand=value+sub[0],sig+sub[1]
                    if less(cand,win): win=cand
                return
            l,h=bounds[t]; v,s=wt[i][i+t+1]
            for x in range(max(l,left-hsum[t+1]),min(h,left-lsum[t+1])+1):
                rr[t]=rem[t+1]-x
                fill(t+1,left-x,value+x*v,sig+x*s)
        v,s=wt[i][i]
        for x in range(max(0,(r-hsum[0]+1)//2),
                       min(n[i]*(n[i]-1)//2,(r-lsum[0])//2)+1):
            fill(0,r-2*x,x*v,x*s)
        return win
    res=opt(tuple(x*y for x,y in zip(a,n)))
    opt.cache_clear()
    assert res is not None
    v,sig=res
    return v,tuple((s,F((sig>>shift[s])&mask,A)) for s in ss if (sig>>shift[s])&mask)

start=monotonic()
counts=Counter()
tests=Counter()
worst=None
for P in walk(0,rem,score(ctr),g&1):
    counts["positive even"]+=1
    if not nx.is_graphical([a for c,b,a in P],method="eg"): continue
    counts["graphical"]+=1
    C=Counter((a,c+b) for c,b,a in P)
    v,W=minfactor(tuple(sorted((a,d,n) for (a,d),n in C.items())))
    Rlo=F(v+sum((c-a)*low(2*(c+b))+b*low(c+b) for c,b,a in P),Q)
    h=len(P)
    e=sum(a for c,b,a in P)//2
    w=sum(F(a,a+1) if a<3 else 1+F((a-3)*(c-2),K) for c,b,a in P)
    H=max(F(D),k-e+sum(b for c,b,a in P)+w)
    S=sum(F(a,c+b) for c,b,a in P)-F(2*v,Q)+F(sum(
        (c-a)*(low(2)+1-low(c+b))**2+b*(Q-low(c+b))**2 for c,b,a in P),Q*Q)
    L=3*(h-1-g)+min(g,2)
    raw=2*(Rlo-((L+1)//2+1))
    pbound=sum(F(1,a+1) for c,b,a in P)
    tmax=min(sum(c-a for c,b,a in P)//2,int(pbound)-1)
    star=2*Rlo-min(h-g+min(g,2)+tmax,2*h-1-w)
    cert=max(raw,star,H-S)
    tests[raw>=0,star>=0,H>=S]+=1
    if worst is None or cert<worst[0]:
        worst=(cert,sorted(Counter(P).items()),W,raw,star,H-S)
    if cert<0:
        print("unresolved profile, NOT a graph",worst,flush=True)
        break
print("counts",dict(counts),"passes (original star, forest star, defect)",dict(tests))
if worst:
    q,P,W,raw,star,df=worst
    print("minimum joint certificate for 2*(1+R-rad)",str(q),"profile",P,
          "exact W = sum coeff*sqrt(s)",[(s,str(v)) for s,v in W],
          "individual bounds",*[str(x) for x in (raw,star,df)])
print("seconds",round(monotonic()-start,2))
```
