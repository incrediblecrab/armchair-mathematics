```python
from itertools import product
from functools import lru_cache
from collections import Counter
import random, time
import numpy as np

start = time.monotonic()
A = [(s*x,s*y,s,s) for s in (1,-1) for x,y in product((0,1,2,5),repeat=2)]
def pair(d,q,x,e):
    z=x*(1-4*e)
    return d+z,min(q+z,d+z-4*max(0,-x if e else x))
def pack(v):
    assert all(-256 <= x < 256 for x in v)
    return sum((x+256) << (10*i) for i,x in enumerate(v))
def flags(n):
    return sum(512 << (10*i) for i in range(n))
def mini(S):
    out=[]; nums=[]
    for v in sorted(set(S)):
        p=pack(v); f=flags(len(v))
        if not any(((p+f-u)&f)==f for u in nums):
            nums.append(p); out.append(v)
    return tuple(out)
@lru_cache(None)
def step(T,j):
    x,y,s,_=A[j]; out=[]
    for d,q,f,z,p,b in T:
        for i in range(3):
            nd,nq=pair(d,q,x,i==0); nf,nz=pair(f,z,y,i==1)
            lo,hi=p+s,b+s
            if i==2:
                if s>0: hi-=4*s
                else: lo-=4*s
                lo,hi=sorted((lo,hi))
            if max(nq,nz,hi-4)<=0: out.append((nd,nq,nf,nz,lo,hi))
    return mini(out)
@lru_cache(None)
def packed(T): return tuple(map(pack,T))
f6=flags(6)
def covers(U,T):
    return all(any(((v+f6-u)&f6)==f6 for u in U) for v in T)
def refs(order):
    W=[()]; S=[((0,)*6,)]; P=[packed(S[0])]
    for w,T in zip(W,S):
        for j in order:
            H=step(T,j); h=packed(H)
            if not any(covers(h,t) for t in P):
                W.append(w+(j,)); S.append(H); P.append(h)
    keep=[i for i,h in enumerate(P) if not any(i!=k and covers(h,t)
            and (k<i or not covers(t,h)) for k,t in enumerate(P))]
    return W,[W[i] for i in keep]
@lru_cache(None)
def labeled(w):
    if not w: return ((0,)*8,)
    out=[]
    for u in labeled(w[:-1]):
        for a in range(4):
            v=tuple(z for i,x in enumerate(A[w[-1]])
                    for z in pair(*u[2*i:2*i+2],x,i==a))
            if max(v[1::2])<=0: out.append(v)
    return mini(out)
def nhard(w):
    return max(sum(3*d+q<=0 for d,q in zip(u[::2],u[1::2]))
               for u in labeled(w))
orders=[("signed lex",sorted(range(32),key=A.__getitem__)),
        ("chores first ascending",list(range(16,32))+list(range(16))),
        ("goods first ascending",list(range(32))),
        ("reverse",list(reversed(range(32))))]
best=None; bestscore=None
for name,order in orders:
    raw,ret=refs(order)
    print("reference generation:",name,len(raw),len(ret),flush=True)
    for tag,ws in (("raw",raw),("irredundant",ret)):
        score=abs(len(ws)-168)
        if len(ws)==168:
            fp=(sum(len(labeled(w)) for w in ws),sum(nhard(w)<3 for w in ws),
                sum(nhard(w)<4 for w in ws))
            print(" fingerprint",tag,fp,flush=True)
            if fp==(1879,18,86): score=-1
        if bestscore is None or score<bestscore:
            bestscore=score; best=(name,tag,ws)
    if bestscore==-1 or time.monotonic()-start>50: break
name,tag,W=best
seeds=sorted(W,key=lambda w:(nhard(w),-len(w),w))
print("selected",name,tag,len(W),"first seeds",seeds[:8],flush=True)

# For each row and ownership mask, store the exact set of admissible exceptional
# magnitudes. Bit k represents q=k/6; cap at the largest ordinary row magnitude.
# Above the cap each post-exception corrected deficit is nonincreasing in q.
M=(5,5,1,1)
N=tuple(6*x+1 for x in M)
ALL=tuple((1<<n)-1 for n in N)
@lru_cache(None)
def domain(i,s,e,d,r):
    b=s*(1-4*e); h=(s>0 and not e) or (s<0 and e)
    return sum(1<<k for k in range(N[i])
               if 6*d+b*k<=4*max(6*r,k if h else 0))
def menu(w,s,v,i):
    a=[(0,0,ALL[i],0)]
    for j in (*w,None,*v):
        out=[[] for _ in range(2)]
        if j is None:
            for e in (0,1):
                out[e]=[(d,r,B & domain(i,s,e,d,r),e+1) for d,r,B,_ in a]
        else:
            x=A[j][i]
            for e in (0,1):
                inc=x*(1-4*e); rr=max(0,-x if e else x)
                for d,r,B,E in a:
                    nd=d+inc; nr=max(r,rr)
                    K=(domain(i,s,E-1,nd,nr) if E else ALL[i] if nd<=4*nr else 0)
                    out[e].append((nd,nr,B&K,E))
        a=out[0]+out[1]
    return [b for _,_,b,_ in a]

@lru_cache(None)
def splits(m):
    n=1<<m
    return sorted(range(n),key=lambda u:(abs(2*u.bit_count()-m),u))
def witness(m,T,required):
    ok=[[((b&k)==k) for b in row] for row,k in zip(T,required)]
    if not all(map(any,ok)): return None
    def split(u,X,Y):
        a=u
        while True:
            if X[a] and Y[u^a]: return a
            if not a: return -1
            a=(a-1)&u
    full=(1<<m)-1
    for u in splits(m):
        a=split(u,ok[0],ok[1])
        if a<0: continue
        t=full^u; b=split(t,ok[2],ok[3])
        if b>=0: return (a,u^a,b,t^b)
    return None

size=int(np.prod(N)); universe=(1<<size)-1
strides=(N[1]*N[2]*N[3],N[2]*N[3],N[3],1)
@lru_cache(maxsize=4096)
def slab(i,b):
    step=strides[i]
    rep=((1<<step)-1)*sum(1<<(step*k) for k in range(N[i]) if (b>>k)&1)
    period=step*N[i]
    return rep*(universe//((1<<period)-1))
def solve(w,s,v):
    m=len(w)+1+len(v); T=[menu(w,s,v,i) for i in range(4)]
    if witness(m,T,ALL) is not None: return 1,True
    left=universe; count=0
    while left:
        idx=(left&-left).bit_length()-1
        ks=tuple((idx//d)%n for d,n in zip(strides,N))
        req=tuple(1<<k for k in ks)
        a=witness(m,T,req)
        if a is None:
            return ("candidate",w,s,v,ks)
        # Enlarge the certificate by making individual rows universal if possible.
        bound=list(req)
        for i in sorted(range(4),key=lambda i:N[i],reverse=True):
            if T[i][a[i]]==ALL[i]:
                bound[i]=ALL[i]; continue
            trial=bound.copy(); trial[i]=ALL[i]
            z=witness(m,T,trial)
            if z is not None: a=z; bound=trial
        box=universe
        for i,h in enumerate(a): box &= slab(i,T[i][h])
        assert (box>>idx)&1
        left &= ~box; count+=1
    return count,False

# Independent replay uses signed integer utilities in sixths and literal
# ownership masks, not the domain table or the two-pair witness search.
def replay(w,s,v,ks):
    U=[tuple(6*x for x in A[j]) for j in w]+[tuple(s*k for k in ks)]+[
       tuple(6*x for x in A[j]) for j in v]
    full=(1<<len(U))-1; unions={0}; counts=[]
    for i in range(4):
        valid=[]
        for mask in range(full+1):
            tot=own=rep=0
            for t,col in enumerate(U):
                x=col[i]; tot+=x
                if mask>>t&1: own+=x; rep=max(rep,-x)
                else: rep=max(rep,x)
                if 4*(own+rep)<tot: break
            else: valid.append(mask)
        unions={a|b for a in unions for b in valid if not a&b}
        counts.append((len(valid),len(unions)))
    return U,counts,full in unions

rng=random.Random(261123782)
hist=Counter(); worst={}; seen=set()
for k in range(10000):
    w=seeds[k%min(40,len(seeds))]
    length=4+(k//40)%4
    s=(-1,-1,1)[(k//3)%3]
    v=tuple(rng.randrange(16)+(16 if rng.random()<0.85 else 0) for _ in range(length))
    if (w,s,v) in seen: continue
    seen.add((w,s,v))
    res=solve(w,s,v)
    if len(res)!=2:
        _,w,s,v,ks=res
        print(res,"independent replay",replay(w,s,v,ks),flush=True)
        break
    boxes,uniform=res
    hist[length,uniform]+=1
    if length not in worst or boxes>worst[length][0]: worst[length]=(boxes,w,s,v)
    if k in (0,39,159) or time.monotonic()-start>220:
        print("progress",k+1,sorted(hist.items()),"worst",worst,flush=True)
    if time.monotonic()-start>220: break
print("completed",sorted(hist.items()),"largest covers",worst,flush=True)
```
