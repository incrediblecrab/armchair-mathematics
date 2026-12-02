```python
from functools import cache
from fractions import Fraction as F
from itertools import combinations as C
from math import comb, factorial
from time import monotonic

# Close the two-leg boundary case directly. Beyond the packing certificate,
# stress four-leg profiles with two large legs, where its local slack was smallest.
N=120
W=factorial(N).bit_length()+2*N+8
base=1<<W
@cache
def bn(n): return tuple(comb(n,i) for i in range(n))
def unpack(h,n):
    out=[]
    for _ in range(n):
        v=h%base
        if 2*v>=base: v-=base
        out.append(v); h=(h-v)>>W
    assert h==0
    return out
def makeh(S,q):
    ss=unpack(S,q+1)
    u=-1; cs=[]
    for i in range(q):
        u+=ss[q-i]-ss[i]; cs.append(u)
    assert cs==cs[::-1] and (-1)**q*cs[0]>0
    h=0
    for v in reversed(cs): h=(h<<W)+v
    return h
def tog(h,q):
    cs=unpack((-1)**q*h,q); g=[]
    for j in range((q-1)//2+1):
        g.append(cs[j]-sum(v*comb(q-1-2*i,j-i) for i,v in enumerate(g)))
    return tuple(g)
def rank(a,b,c): return min(a+b+c,2+b+c,3+c,4)
@cache
def T(a,b,c):
    r=rank(a,b,c); q=a+b+c-r
    I=sum(v*T(i,b,c)[0] for i,v in enumerate(bn(a)))
    J=sum(v*T(a,j,c)[1] for j,v in enumerate(bn(b)))
    h=0
    if q and (not a or rank(a-1,b,c)==r) and (not b or rank(a,b-1,c)==r) and (not c or rank(a,b,c-1)==r):
        K=sum(v*T(a,b,k)[2] for k,v in enumerate(bn(c)))
        h=makeh(I+J+K,q)
    return h,h+I,h+I+J
@cache
def G(n,l=0,p=0):
    a,b,c=(l,p-l,n-p) if p else (l,0,n-l)
    assert rank(a,b,c)==4 and n<=N
    g=tog(T(a,b,c)[0],n-4)
    if T.cache_info().currsize>40000: T.cache_clear()
    return g
def ev(g,t):
    if t is None: return (-1)**(len(g)-1)*g[-1]
    a,b=t.as_integer_ratio(); h=g[-1]; v=1
    for w in g[-2::-1]:
        v*=b; h=w*v-a*h
    return h
@cache
def sep(n):
    g=G(n); d=len(g)-1
    if not d: return (F(0),)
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

@cache
def two(a,b):
    # Rank min(2,a)+min(2,b). Nonempty cyclic iff all occupied legs have >=3.
    q=a+b-min(2,a)-min(2,b)
    I=sum(v*two(i,b)[0] for i,v in enumerate(bn(a)))
    h=0
    if q and a not in (1,2) and b not in (1,2):
        J=sum(v*two(a,j)[1] for j,v in enumerate(bn(b)))
        h=makeh(I+J,q)
    return h,h+I

start=monotonic()
profiles=signs=bad=0; worst=None
for n in range(6,79):
    ts=sep(n)
    for a in range(3,n//2+1):
        b=n-a; g=tog(two(a,b)[0],n-4)
        if n==6: assert g==(1,)
        profiles+=1
        for j,t in enumerate(ts):
            m=(-1)**j*ev(g,t); u=(-1)**j*ev(G(n),t)
            signs+=1; bad+=m<=0
            if worst is None or m*worst[1]<worst[0]*u: worst=m,u,(a,b,j,str(t))
            if m<=0: print("two-leg separator lead",a,b,j,str(t),g,flush=True)
print("two-leg direct",profiles,signs,bad,"min signed/uniform >=",
      F(10**8*worst[0]//worst[1],10**8),worst[2],flush=True)
two.cache_clear()
p=[[0]*79 for _ in range(27)]
p[0][0]=1
for l in range(3,79):
    for k in range(1,27):
        for n in range(l,79): p[k][n]+=p[k-1][n-l]
print("unordered profiles n<=78, broken down by k:",[(k,sum(p[k])) for k in range(2,27)],
      "grand total",sum(sum(row) for row in p[2:]),flush=True)

def add(*gs): return tuple(map(sum,zip(*gs)))
def sub(g,h): return tuple(a-b for a,b in zip(g,h))
@cache
def delta(n,legs):
    p=sum(legs); dp=sub(G(n,0,p),G(n))
    return add(dp,*(sub(sub(G(n,l,p),G(n,l)),dp) for l in legs))
pairs=list(C(range(4),2)); triples=list(C(range(4),3))
def optimize(s):
    n=sum(s); u=G(n); ts=sep(n)
    g0=add(u,*(sub(G(n,l),u) for l in s))
    ds={B:delta(n,tuple(sorted(s[i] for i in B))) for B in pairs+triples}
    bad=0; worst=None; opts=set()
    for j,t in enumerate(ts):
        e=(-1)**j; m0=e*ev(g0,t)
        dsj={B:e*ev(g,t) for B,g in ds.items()}
        cases=[]
        for B in [()]+triples:
            # At most one triple is possible on four legs.
            pack=tuple(A for A in pairs if dsj[A]<0 and not set(A)<=set(B))
            if B: pack+=(B,)
            cases.append((m0+sum(dsj[A] for A in pack),pack))
        m,pack=min(cases); opts.add(tuple(sorted(map(len,pack))))
        assert m==e*ev(add(g0,*(ds[A] for A in pack)),t)
        if m<=0:
            bad+=1
            print("FOUR-LEG SEPARATOR LEAD",s,j,str(t),pack,add(g0,*(ds[A] for A in pack)),flush=True)
        uv=e*ev(u,t)
        if worst is None or m*worst[1]<worst[0]*uv: worst=m,uv,(s,j,str(t),pack)
    return bad,worst,opts

for n in (84,96,108,120):
    worst=None; shapes=set(); fails=0; count=0
    for b in (3,4):
        rem=n-3-b
        for a in sorted({b,rem//4,rem//3,rem//2}):
            s=(3,b,a,rem-a)
            f,w,opts=optimize(s)
            fails+=f; count+=1; shapes|=opts
            if worst is None or w[0]*worst[1]<worst[0]*w[1]: worst=w
    print("four-leg stress",n,"profiles",count,"exact packing minima",count*len(sep(n)),
          "failures",fails,"min ratio floor at 1e-8",F(10**8*worst[0]//worst[1],10**8),worst[2],
          "shapes",shapes,"elapsed",round(monotonic()-start,1),flush=True)
    T.cache_clear()
    if monotonic()-start>210: break
```
