```python
from functools import cache
from fractions import Fraction as F
from math import comb, factorial, lcm
from time import monotonic

# Complete all unused pairs before charging blocks. This avoids requiring
# the payments from individual legs to be positive.
N=78
W=factorial(N).bit_length()+2*N+8
base=1<<W
@cache
def bn(n): return tuple(comb(n,i) for i in range(n))
def rank(a,b,c): return min(a+b+c,2+b+c,3+c,4)
def unpack(h,n):
    out=[]
    for _ in range(n):
        v=h%base
        if 2*v>=base: v-=base
        out.append(v); h=(h-v)>>W
    assert h==0
    return out
@cache
def T(a,b,c):
    r=rank(a,b,c); q=a+b+c-r
    I=sum(v*T(i,b,c)[0] for i,v in enumerate(bn(a)))
    J=sum(v*T(a,j,c)[1] for j,v in enumerate(bn(b)))
    h=0
    if q and (not a or rank(a-1,b,c)==r) and (not b or rank(a,b-1,c)==r) and (not c or rank(a,b,c-1)==r):
        K=sum(v*T(a,b,k)[2] for k,v in enumerate(bn(c)))
        s=unpack(I+J+K,q+1)
        u=-1; cs=[]
        for j in range(q):
            u+=s[q-j]-s[j]; cs.append(u)
        assert cs==cs[::-1] and (-1)**q*cs[0]>0
        for v in reversed(cs): h=(h<<W)+v
    return h,h+I,h+I+J
def G(n,l=0,p=0):
    a,b,c=(l,p-l,n-p) if p else (l,0,n-l)
    assert rank(a,b,c)==4
    L=n-5; h=unpack((-1)**(n-4)*T(a,b,c)[0],L+1)
    g=[]
    for j in range(L//2+1):
        g.append(h[j]-sum(v*comb(L-2*i,j-i) for i,v in enumerate(g)))
    return tuple(g)
def ev(g,t):
    if t is None: return (-1)**(len(g)-1)*g[-1]
    a,b=t.as_integer_ratio(); h=g[-1]; v=1
    for w in g[-2::-1]:
        v*=b; h=w*v-a*h
    return h
def sep(n):
    g=G(n); d=len(g)-1
    if n==15: z=(F(0),F(15,4096),F(7,128),F(9,32),F(2),None)
    else:
        for step in (8,32,128):
            best=[]
            for e in range(-n-6,13):
                scale=F(2)**e
                for k in range(step,2*step):
                    t=scale*k/step; v=ev(g,t)
                    if not v: continue
                    sign=1 if v>0 else -1
                    if not best or best[-1][0]!=sign: best.append((sign,t,0,1))
                    den=ev(g,-t)
                    if abs(v)*best[-1][3]>best[-1][2]*den: best[-1]=(sign,t,abs(v),den)
            if len(best)==d+1: break
        assert len(best)==d+1,(n,len(best),d)
        z=(F(0),*(row[1] for row in best[1:-1]),None)
    assert len(z)==d+1 and all((-1)**j*ev(g,t)>0 for j,t in enumerate(z))
    return z

def run(n):
    ts=sep(n)
    def signed(l=0,p=0):
        g=G(n,l,p)
        return tuple((-1)**j*ev(g,t) for j,t in enumerate(ts))
    V=signed()
    lines={l:signed(l) for l in range(3,n-5)}
    Q=lcm(*(n-l for l in lines)); A=n*Q
    rates={l:tuple((v*l+n*(u-v))*(Q//(n-l)) for v,u in zip(V,vs))
           for l,vs in lines.items()}
    edgecount=edgebad=blocks=blockbad=barebad=0; worst=None; first=None
    for p in range(6,n-2):
        P=signed(0,p); dp=tuple(u-v for u,v in zip(P,V))
        mix={l:tuple(lp-line-d for lp,line,d in zip(signed(l,p),lines[l],dp))
             for l in range(3,p-2)}
        inc={l:tuple(A*x+(p-l)*y for x,y in zip(xs,rates[l])) for l,xs in mix.items()}
        for l in range(3,p//2+1):
            m=p-l
            for j in range(len(V)):
                c=dp[j]+mix[l][j]+mix[m][j]
                edgecount+=1; edgebad+=c>=0
                bare=m*rates[l][j]+l*rates[m][j]
                barebad+=bare<=0
                if c>=0 and bare<=0 and first is None: first=('pair',n,j,l,m,c,bare)
        for j,v in enumerate(V):
            f=[0]+[None]*p; prev=[0]*(p+1)
            for l,xs in inc.items():
                x=xs[j]
                for u in range(l,p+1):
                    if f[u-l] is None: continue
                    h=f[u-l]+x
                    if f[u] is None or h<f[u]:
                        f[u]=h;prev[u]=l
            # Reconstruct a minimizer independently of the unbounded-knapsack loop.
            assert f[p] is not None
            slack=A*dp[j]+f[p]
            blocks+=1; blockbad+=slack<=0
            if worst is None or slack*worst[1]<worst[0]*A*v:
                legs=[]; u=p
                while u:
                    l=next(l for l,xs in inc.items() if l<=u and f[u-l] is not None and f[u]==f[u-l]+xs[j])
                    legs.append(l); u-=l
                worst=(slack,A*v,(n,j,str(ts[j]),p,tuple(legs)))
            if slack<=0 and first is None: first=('block',n,j,p,slack)
    return (edgecount,edgebad,barebad,blocks,blockbad),worst,first

start=monotonic(); counts=(0,)*5; worst=None; first=None
for n in range(9,N+1):
    c,w,lead=run(n)
    counts=tuple(a+b for a,b in zip(counts,c))
    if first is None and lead is not None:
        first=lead; print("first unresolved bound",first,flush=True)
    if worst is None or w[0]*worst[1]<worst[0]*w[1]: worst=w
    if n%6==0 or n==N or monotonic()-start>225:
        print("n through",n,"(pair tests, nonnegative pair costs, nonpositive unordered pair budgets, block minima, nonpositive block minima)",counts,
              "global slack/V >",F((1000000*worst[0])//worst[1],1000000),
              "at",worst[2],"seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>225: break
print("last n",n,"unresolved",first,"global slack/V exactly",F(worst[0],worst[1]),worst[2],flush=True)
```
