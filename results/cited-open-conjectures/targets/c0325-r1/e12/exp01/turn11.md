```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from math import gcd
from time import monotonic
import numpy as np
from sympy.polys.domains import ZZ
from sympy.polys.factortools import dup_zz_factor
from sympy.polys.euclidtools import dup_inner_gcd
from sympy.polys.densearith import dup_exquo

# |S|=12 forces the ownership pattern 2,1,...,1. Exhaust all marked
# red+p types constructible from a frame with one scalar placement.
def bits(m):
    while m:
        b=m&-m; m-=b
        yield b.bit_length()-1

@lru_cache(None)
def lines(n,T):
    P={1<<i|1<<j for i in range(n) for j in range(i)}
    for m in T:
        for i,j in combinations(bits(m),2): P.remove(1<<i|1<<j)
    return tuple(sorted(P.union(T)))

def packs(L,k=0,used=0):
    yield ()
    for i in range(k,len(L)):
        if not L[i]&used:
            for t in packs(L,i+1,used|L[i]): yield (L[i],)+t

@lru_cache(None)
def table(sizes):
    n=sum(sizes); off=0; groups=[]
    for s in sizes:
        groups.append(tuple(permutations(range(off,off+s)))); off+=s
    a=np.asarray([sum(p,()) for p in product(*groups)],dtype=np.uint16)
    z=np.zeros((len(a),1<<n),dtype=np.uint8)
    for i in range(n):
        z[:,1<<i:2<<i]=z[:,:1<<i]|((1<<a[:,i:i+1]).astype(np.uint8))
    return z

def maps(n,T):
    c=(0,)*n
    while True:
        sig=[(c[i],tuple(sorted(tuple(sorted(c[j] for j in bits(m))) for m in T if m>>i&1))) for i in range(n)]
        ids={v:j for j,v in enumerate(sorted(set(sig)))}
        d=tuple(ids[v] for v in sig)
        if c==d:break
        c=d
    order=sorted(range(n),key=lambda j:c[j]); p=[order.index(i) for i in range(n)]
    def f(m):return sum(1<<p[i] for i in bits(m))
    def inv(m):return sum(1<<order[i] for i in bits(m))
    return f,inv,table(tuple(Counter(c)[i] for i in range(max(c)+1)))

def canon(n,T):
    if not T:return ()
    f,inv,z=maps(n,T); a=np.sort(z[:,[f(m) for m in T]],axis=1)
    for i in range(len(T)):
        if len(a)==1:break
        a=a[a[:,i]==a[:,i].min()]
    return tuple(map(int,a[0]))

def orbitpacks(n,T):
    f,inv,z=maps(n,T); target=sorted(f(m) for m in T)
    if T:z=z[np.all(np.sort(z[:,target],axis=1)==target,axis=1)]
    seen=set()
    for H in packs(lines(n,T)):
        if H in seen:continue
        if H and len(z)>1:
            val=np.unique(np.sort(z[:,[f(m) for m in H]],axis=1),axis=0)
            seen.update(tuple(sorted(inv(int(m)) for m in row)) for row in val)
        yield H

def marked():
    ts={()}
    for n in range(2,8):
        ts={canon(n+1,tuple(m for m in T if m not in H)+tuple(m|1<<n for m in H))
            for T in ts for H in orbitpacks(n,T)}
    for T in sorted(ts):
        for H in sorted(orbitpacks(8,T)):
            S=tuple(m for m in lines(8,T) if m not in H)
            if len(S)==12:yield T,H,S

def construction(U):
    @lru_cache(None)
    def advance(mask,free):
        if mask==511:return ()
        options=[]
        for j in bits(511^mask):
            ls=[m&mask for m in U if m>>j&1 and (m&mask).bit_count()>=2]
            if len(ls)>=2:
                t=advance(mask|1<<j,free)
                return None if t is None else ((j,tuple(ls[:2])),)+t
            if ls and free:options.append((j,tuple(ls)))
        for j,ls in options:
            t=advance(mask|1<<j,False)
            if t is not None:return ((j,ls),)+t
    for F in combinations(range(9),4):
        m=sum(1<<i for i in F)
        if all((k&m).bit_count()<=2 for k in U):
            seq=advance(m,True)
            if seq is not None:return F,seq

# Exact Z[t], with checked bounds for balanced Kronecker encoding.
B=1<<112
@lru_cache(120000)
def coeff(v):
    ds=[]
    while v:
        a=v&(B-1)
        if a>=B//2:a-=B
        ds.append(a); v=(v-a)//B
    return tuple(reversed(ds))
def pack(d):
    v=0
    for a in d:v=B*v+int(a)
    return v
@lru_cache(120000)
def bound(a):
    return max(sum(map(abs,coeff(v))) for v in a)
def normalize(p):
    ds=[list(coeff(v)) for v in p]
    h=next((x for x in ds if x),[])
    if not h:return (0,0,0)
    for x in ds:
        if x and h!=[1]:h=dup_inner_gcd(h,x,ZZ)[0]
    if h!=[1]:ds=[dup_exquo(x,h,ZZ) if x else [] for x in ds]
    a=tuple(pack(x) for x in ds)
    return tuple(-v for v in a) if a<(0,0,0) else a
def raw(a,b):
    assert 2*bound(a)*bound(b)<B//2
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
@lru_cache(100000)
def join(a,b):return normalize(raw(a,b))
def dot(a,b):
    assert 3*bound(a)*bound(b)<B//2
    return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
@lru_cache(160000)
def factors(f):
    if len(f)<=1:return frozenset()
    if len(f)==2:return frozenset((f,))
    return frozenset(tuple(map(int,g)) for g,e in dup_zz_factor(list(f),ZZ)[1])
@lru_cache(160000)
def fac(v):
    f=coeff(v)
    if len(f)<2:return frozenset()
    g=gcd(*f)
    if f[0]<0:g=-g
    return factors(tuple(x//g for x in f))
zero=(0,0,0)
def realize(U,formula):
    F,seq=formula
    A=dict(zip(F,[(1,0,0),(0,1,0),(0,0,1),(1,1,1)]))
    for j,ls in seq:
        pairs=[tuple(A[i] for i in list(bits(m))[:2]) for m in ls]
        if len(ls)==1:
            a,b=pairs[0]
            assert bound(a)+bound(b)<B//2
            A[j]=normalize(tuple(x+B*y for x,y in zip(a,b)))
        else:A[j]=join(*(join(*pair) for pair in pairs))
        if A[j]==zero:return
    A=tuple(A[i] for i in range(9))
    bad=set();req=None
    for i,j,k in combinations(range(9),3):
        v=dot(raw(A[i],A[j]),A[k])
        if any(m>>i&m>>j&m>>k&1 for m in U):
            if v:req=fac(v) if req is None else req&fac(v)
        elif not v:return
        else:bad.update(fac(v))
    if req is not None:
        req=req-bad
        if not req:return
    return A,bad,req

def representatives(T,H,S):
    f,inv,z=maps(8,T)
    for subset in (T,H):
        if subset:
            q=sorted(f(m) for m in subset)
            z=z[np.all(np.sort(z[:,q],axis=1)==q,axis=1)]
    seen=set()
    for m,n in combinations(S,2):
        if m&n or (m,n) in seen:continue
        orbit={tuple(sorted((inv(int(a)),inv(int(b))))) for a,b in z[:,[f(m),f(n)]]}
        seen|=orbit
        yield m,n,len(orbit)

def solve(A,basebad,req,S,L,J):
    m0,m1=J; u=join(L[m0],L[m1])
    p=A[8]; bad=set(basebad)
    other=[m for m in S if m not in J]
    pencil=[join(p,r) for r in A[:8]]
    vbad=[dot(u,l) for l in pencil]+[dot(u,L[m]) for m in other]
    if 0 in vbad:return "invalid",0,None
    for v in vbad:bad.update(fac(v))
    if req is not None and not req-bad:return "invalid",0,None
    rays=[join(u,q) for q in A]
    V=[];cs=[];vf=[];rows=[]
    for m in other:
        row=0
        for j in bits(511&~(m0|m1|m)):
            x=join(L[m],rays[j])
            vbad=[dot(x,l) for l in pencil]+[dot(x,L[n]) for n in S if n!=m]
            vbad.extend(dot(rays[j],q) for k,q in enumerate(A) if k!=j)
            if 0 in vbad:continue
            forbidden=set().union(*(fac(v) for v in vbad))-bad
            if req is not None and not req-bad-forbidden:continue
            row|=1<<len(V);V.append((m,x));cs.append(j);vf.append(forbidden)
        if not row:return "empty",0,None
        rows.append(row)
    N=len(V)
    generic=[{} for _ in V];events={};new=set()
    for i,k in combinations(range(N),2):
        m,x=V[i];n,y=V[k]
        if m==n:continue
        if cs[i]==cs[k]:
            generic[i][k]=generic[k][i]=cs[i];continue
        l=raw(x,y)
        ev={};ident=[]
        banned=bad|vf[i]|vf[k]
        for j in bits(511&~(m|n|(1<<cs[i])|(1<<cs[k]))):
            v=dot(l,A[j])
            if not v:ident.append(j);continue
            ff=fac(v)-banned
            if req is not None:ff&=req
            for h in ff:ev.setdefault(h,[]).append(j)
        if len(ident)>1:continue
        if ident:
            generic[i][k]=generic[k][i]=ident[0]
            for h in ev:events.setdefault(h,[]).append((i,k,-1))
        else:
            for h,cc in ev.items():
                if len(cc)==1:
                    events.setdefault(h,[]).append((i,k,cc[0]));new.add(h)
    def test(h):
        c=[d.copy() for d in generic]
        if h:
            for i,k,v in events.get(h,()):
                if v<0:del c[i][k];del c[k][i]
                else:c[i][k]=c[k][i]=v
        avail=sum(1<<i for i in range(N) if h not in vf[i])
        adj=[sum(1<<j for j in d) for d in c]
        def rec(rr,avail,z,col):
            if not rr:return z if col==255 else None
            ix=min(range(len(rr)),key=lambda i:(rr[i]&avail).bit_count())
            for k in bits(rr[ix]&avail):
                nc=col|(1<<cs[k])
                for i in z:nc|=1<<c[i][k]
                sol=rec(rr[:ix]+rr[ix+1:],avail&adj[k],z+(k,),nc&255)
                if sol is not None:return sol
        return rec(rows,avail,(),0)
    strata=[None,*sorted(new)] if req is None else sorted(req-bad)
    for h in strata:
        sol=test(h)
        if sol is not None:return "survivor",len(strata),(h,[(V[k][0],cs[k]) for k in sol])
    return "excluded",len(strata),None

start=monotonic();cases=[];rawtypes=0
for T,H,S in marked():
    rawtypes+=1
    U=tuple(m for m in T if m not in H)+tuple(m|256 for m in H)
    f=construction(U)
    if f is not None:cases.append((T,H,S,U,f))
print("S=12 types",rawtypes,"at most one parameter",len(cases),flush=True)
counts=Counter();vis=Counter();strata=0;completed=0
for ix,(T,H,S,U,f) in enumerate(cases):
    rep=realize(U,f)
    if rep is None:counts["unrealizable marked type"]+=1
    else:
        A,bad,req=rep
        L={m:join(*(A[i] for i in list(bits(m))[:2])) for m in S}
        for a,b,w in representatives(T,H,S):
            status,n,obj=solve(A,bad,req,S,L,(a,b))
            counts[status]+=w;vis[status]+=1;strata+=n
            if obj:
                print("ALGEBRAIC CANDIDATE",ix,T,H,f,(a,b),obj,flush=True)
                break
        else:
            completed+=1
            if ix%8==0:print("through index",ix,"strata",strata,"seconds",round(monotonic()-start,1),flush=True)
            if monotonic()-start>245:break
            continue
        break
    completed+=1
    if monotonic()-start>245:break
print("complete types",completed,"of",len(cases),"weighted anchor counts",dict(counts),
      "anchor orbits",dict(vis),"generic/irreducible-factor graphs",strata,
      "next index",completed,"seconds",round(monotonic()-start,1))
```
