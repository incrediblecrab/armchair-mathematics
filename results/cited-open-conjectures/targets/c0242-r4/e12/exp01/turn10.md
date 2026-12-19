```python
from math import comb, gcd, isqrt, log2, prod
from functools import lru_cache
from itertools import product
from time import monotonic
import numpy as np

# Reimpose Boolean compatibility between the two reflected sectors.
# S=F(d)+F(n-d), T=F(d)-F(n-d). Before the first asymmetric shell e,
# S is binary after division by 2. At e, S=1 and reflection permits T=+1.
# Thus a failed binary-prefix join gives an upper bound on e, not by itself
# an exclusion of the proposed minimum occupied shell s.
def prepare(n,b,j):
    C=[]
    u=1
    for d in range(b):
        x=2*d-n
        v=u*x**j
        C.append((v,v*x*x))
        u=-u*(n-d)//(d+1)
    g=B=c=0
    tail=[None]*(b+1)
    tail[b]=(0,0,0)
    for d in reversed(range(b)):
        a=abs(C[d][0])
        y=(2*d-n)**2
        if not g:
            g,B,c=a,y,0
        else:
            h=gcd(a,g)
            A,G=a//h,g//h
            c=G*gcd(c,A*(y-B))
            B+=(pow(A,-1,G) if G>1 else 0)*A*(y-B)
            if c: B%=c
            g=h
        tail[d]=g,B,c
    cuts=[t for t in range(1,b+1) if tail[t][:1]!=tail[t-1][:1] or
          tail[t][2]!=tail[t-1][2]]
    return C,tail,cuts

def member(L,v):
    x,y=v
    g,b,c=L
    if not g: return not (x or y)
    return not x%g and (not (y-b*x)%(g*c) if c else y==b*x)

def keys(z,rad,m):
    D=prod(rad)
    large=(2*len(z)+3)*m>=1<<62
    a=np.empty(D,dtype=object if large else np.int64)
    a[0]=0
    h=1
    for v,r in zip(z,rad):
        for i in range(1,r):
            a[i*h:(i+1)*h]=a[:h]+i*v
        h*=r
    return a%m

def apply(C,rad,w,v):
    x,y=v
    for (u,z),r in zip(C,rad):
        w,d=divmod(w,r)
        if d:
            x+=d*u
            y+=d*z
        if not w: break
    return x,y

def split(rad,N):
    A=1
    B=prod(rad)
    best=(max(N,B),0,N,B)
    for k,r in enumerate(rad,1):
        A*=r
        B//=r
        best=min(best,(max(N*A,B),k,N*A,B))
    return best

def join(C,rad,L,states,cap):
    N=len(states)
    D=prod(rad)
    if N*D<=1000 or not L[0]*L[2]:
        if N*D>200000: return None
        return {u for v in states for i in range(D) if member(L,u:=apply(C,rad,i,v))}
    _,k,queries,master=split(rad,N)
    if master>5200000 or queries>6500000: return None
    states=list(states)
    g,b,c=L
    forms=[]
    admiss=[True]*N
    for j,m in enumerate((g,g*c)):
        z=[v-b*u if j else u for u,v in C]
        ss=[v-b*u if j else u for u,v in states]
        G=gcd(m,*z)
        admiss=[a and not t%G for a,t in zip(admiss,ss)]
        m//=G
        if m>1:
            forms.append((m,[x//G%m for x in z],[x//G%m for x in ss]))
    valid=[i for i in range(N) if admiss[i]]
    if not valid: return set()
    A=np.zeros(master,dtype=np.int64)
    lp=[]
    for m,z,ss in forms:
        base=min(m,1<<30)
        A=A*base+np.asarray(keys(z[k:],rad[k:],m)%base,dtype=np.int64)
        lp.append((m,base,keys([(-t)%m for t in z[:k]],rad[:k],m),ss))
    order=np.argsort(A,kind="stable").astype(np.int32)
    A=A[order]
    h=prod(rad[:k])
    bs=max(1,65536//h)
    out=set()
    matches=0
    for l in range(0,len(valid),bs):
        ids=valid[l:l+bs]
        w=np.zeros((len(ids),h),dtype=np.int64)
        for m,base,la,ss in lp:
            u=np.array([(-ss[i])%m for i in ids],dtype=object if m>=1<<61 else np.int64)
            w=w*base+np.asarray((la[None,:]+u[:,None])%m%base,dtype=np.int64)
        w=w.ravel()
        lo=np.searchsorted(A,w)
        ok=np.flatnonzero(A[np.minimum(lo,len(A)-1)]==w)
        hi=np.searchsorted(A,w[ok],"right")
        matches+=int(np.sum(hi-lo[ok]))
        if matches>3*cap: return None
        for i,end in zip(ok,hi):
            ib,q=divmod(int(i),h)
            for x in order[lo[i]:end]:
                v=apply(C,rad,q+h*int(x),states[ids[ib]])
                if member(L,v):
                    out.add(v)
                    if len(out)>cap: return None
    return out

def search(P,s,kind,e,deadline,stop,cap=18000):
    C,T,cuts=P
    # Return "empty" only after a complete, collision-preserving join.
    base=(1 if kind in ("binary","difference") or e==s else 2)
    states={(base*C[s][0],base*C[s][1])}
    a=s+1
    peak=1
    while True:
        states={v for v in states if member(T[a],v)}
        if not states: return "empty",a,peak
        if a>=deadline: return "open",a,peak
        if monotonic()>stop: return "budget",a,peak
        opts=[]
        rad=[]
        V=[]
        offx=offy=0
        for d in range(a,min(deadline,a+48)):
            u,v=C[d]
            if kind=="binary":
                r=2
            elif kind=="difference":
                r=3
                offx-=u
                offy-=v
            elif d<e:
                r=2
                u*=2
                v*=2
            elif d==e:
                r=1
                offx+=u
                offy+=v
            else:
                r=3
            if r>1:
                V.append((u,v))
                rad.append(r)
            t=d+1
            if prod(rad)*len(states)>5200000*6500000: break
            if t not in cuts and t!=deadline: continue
            _,_,q,m=split(rad,len(states))
            if m>5200000 or q>6500000: continue
            g,_,c=T[a]
            G,_,cc=T[t]
            gain=(log2((G//g)*((G*cc)//(g*c))) if c and cc else 100000)
            pred=log2(len(states)*prod(rad))-gain
            if pred>log2(cap)+2: continue
            opts.append(((max(0,pred)+0.4*log2(max(q,m)),pred),t,V[:],rad[:],offx,offy))
            if pred<=-4: break
        for _,t,V,rad,x,y in sorted(opts,key=lambda z:z[0])[:5]:
            if monotonic()>stop: break
            nxt=join(V,rad,T[t],{(i+x,j+y) for i,j in states},cap)
            if nxt is not None:
                a,states=t,nxt
                peak=max(peak,len(nxt))
                break
        else:
            return "budget",a,peak
        if monotonic()>stop and states: return "budget",a,peak

def reference(n):
    b=n//2+1
    for j in (0,1):
        P=prepare(n,b,j)
        C=P[0]
        for kind in (("difference",) if j==0 else ("binary","mixed")):
            for s in range(b):
                for e in ([s,min(b-1,s+2)] if kind=="mixed" else [s]):
                    allowed=[]
                    for d in range(s,b):
                        if kind=="binary":
                            allowed.append((1,) if d==s else (0,1))
                        elif kind=="difference":
                            allowed.append((1,) if d==s else (-1,0,1))
                        elif d==e:
                            allowed.append((1,))
                        elif d<e:
                            allowed.append((2,) if d==s else (0,2))
                        else:
                            allowed.append((0,1,2))
                    ok=any(all(sum(x*v[j] for x,v in zip(w,C[s:]))==0 for j in range(2))
                           for w in product(*allowed))
                    result=search(P,s,kind,e,b,monotonic()+2)[0]
                    assert result==("open" if ok else "empty"),(n,s,kind,e,result,ok)
    print("mixed-radix / first-asymmetry exhaustive control",n,flush=True)

for n in (15,19):
    reference(n)

n,b=8225,4073
S=prepare(n,b,1)
T=prepare(n,b,0)
minima=[233,234,235,437,438,439,440,815,833,943,944,945,946,947,
        1279,1280,1281,1282,1283,1705,1706,1707,1708,1709,2447,3079]
clock=monotonic()
ends={}
for s in minima:
    st,t,peak=search(S,s,"binary",None,min(s+115,b),min(clock+65,monotonic()+4))
    ends[s]=t if st=="empty" else None
    print("minimum",s,"all-paired binary prefix",st,"through",t-1,"peak",peak,flush=True)
# Shared sieve: T before e is identically zero regardless of the location
# of the first paired shell. Reflection normalizes the sign at e independently.
possible={}
for e in sorted({i for s,t in ends.items() if t for i in range(s,t)}):
    st,t,peak=search(T,e,"difference",e,min(e+90,b),min(clock+175,monotonic()+1.3))
    possible[e]=st!="empty"
left={}
for s,t in ends.items():
    if t is None:
        left[s]=None
        continue
    E=[e for e in range(s,t) if possible[e]]
    still=[]
    for e in E:
        if monotonic()>clock+245:
            still.append(e)
            continue
        st,_,_=search(S,s,"mixed",e,min(t+32,b),min(clock+245,monotonic()+1.5))
        if st!="empty": still.append(e)
    print("min occupied",s,"first asymmetric shell candidates after T sieve",E,
          "after Boolean-compatible S sieve",still,flush=True)
    if still: left[s]=still
print("unresolved (None=no asymmetry deadline)",left,"elapsed",round(monotonic()-clock,2),flush=True)
```
