```python
from itertools import combinations
from functools import reduce, lru_cache
from operator import xor
from math import gcd, prod, isqrt, comb
from fractions import Fraction as F
from collections import Counter, defaultdict
from heapq import heapify, heappush, heappop
from time import monotonic
from hashlib import sha256
import numpy as np

starttime = monotonic()
primes = (2,3,5,7,11,13,17,19,23)
good = (7,11,13,17,19,23,29,31,37,41,43)
@lru_cache(maxsize=90000)
def fac(z):
    z=abs(z); out={}
    for p in primes:
        while z%p==0:
            z//=p; out[p]=out.get(p,0)+1
        if z==1: break
    assert z==1
    return out
@lru_cache(None)
def char(z):
    return int(z<0)+sum((k%2)<<(primes.index(p)+1) for p,k in fac(z).items())
def rat(a,b):
    g=gcd(a,b)*(1 if b>0 else -1)
    return a//g,b//g
def model(H):
    best=frame=None
    for A in (H,H[::-1]):
        for i in range(6):
            J=A[i:]+A[:i]
            a,b,c=J[:3]; u=b-c; v=b-a
            twist=char(u)^char(a-c)^char(v)^reduce(xor,(char(h-c) for h in H if h!=c))
            key=tuple(rat(u*(h-a),v*(h-c)) for h in J[3:])+(twist,)
            if best is None or key<best: best,frame=key,(u,-u*a,v,-v*c)
    return best,frame
def mob(M,z):
    a,b,c,d=M
    if z is None: return F(a,c) if c else None
    return (a*z+b)/(c*z+d) if c*z+d else None
def inv(M):
    a,b,c,d=M
    return d,-b,-c,a
def affine(S):
    lo,hi=S[0],S[-1]; g=gcd(*(h-lo for h in S))
    K=tuple((h-lo)//g for h in S); R=tuple((hi-h)//g for h in reversed(S))
    return (K,lo,g) if K<=R else (R,hi,-g)

raw={}; mods={}; ids={}; rep={}
for r in combinations(range(1,29),5):
    S=(0,)+r; H,b,d=affine(S)
    if H not in mods:
        key,M=model(H); k=ids.setdefault(key,len(ids)); mods[H]=k,M
        if k not in rep or (H[-1],H)<(rep[k][-1],rep[k]): rep[k]=H
    raw[S]=(mods[H][0],H,b,d)
N=comb(28,6); K=len(ids)
assert (N,K)==(376740,48197)
Pids=np.empty((N,7),dtype=np.int32)
for i,r in enumerate(combinations(range(1,29),6)):
    P=(0,)+r
    Pids[i]=[raw[tuple(h-r[0] for h in r)][0]]+[raw[P[:j]+P[j+1:]][0] for j in range(1,7)]
Pids.sort(axis=1)
different=np.ones(Pids.shape,dtype=bool); different[:,1:]=Pids[:,1:]!=Pids[:,:-1]
rr,cc=np.nonzero(different); labels=Pids[rr,cc]
perm=np.argsort(labels,kind="stable")
adj=rr[perm].astype(np.int32); ptr=np.r_[0,np.cumsum(np.bincount(labels,minlength=K))]
del rr,cc,labels,perm,different,Pids
def incident(k): return adj[ptr[k]:ptr[k+1]]

prior={tuple(map(int,t)):() for t in """012356 012347 012457 012378 013478 023579
023468 014569 012578 013469 012389 012689 012679 013458 012479 012369 013459
012459 014679 023569 013579 012349 012345 012456 023457 012567 012678 014589
013578 023568 012789 034569 012468""".split()}
for item in """013679:9 012348:-4/3 013479:-7/3 012346:-12/7 012357:-5/3
012467:14 012469:-16,-3/2 014568:-10/3 012368:-18/11 012458:-20/13
023458:-20/7 013569:-15/7 013457:-21/5,-5/2 012568:4 012489:6 012579:3
013589:27 012379:-21/13 012359:-15/11 015679:-21/5 024569:-15/4 023469:-48/17""".split():
    tag,x=item.split(':'); prior[tuple(map(int,tag))]=tuple(map(F,x.split(',')))
prior.update({(0,1,5,6,8,10):(F(-25,4),F(-4)),(0,1,3,7,9,12):(F(-25,3),F(3)),
              (0,2,5,6,9,12):(F(-20,3),F(-9,2)),(0,1,4,5,6,14):(F(-16,3),F(-7,2),F(-2))})
def square(z):
    z=F(z)
    return z>=0 and isqrt(z.numerator)**2==z.numerator and isqrt(z.denominator)**2==z.denominator
def coordinates(H,extra):
    Z={None,*map(F,H),*(-t for t in extra)}
    assert all(square(prod(z-h for h in H)) for z in Z if z is not None)
    return frozenset(mob(mods[H][1],z) for z in Z)
complete={}; listed={}; unresolved=np.ones(N,dtype=bool)
for H,ts in prior.items():
    k=mods[H][0]; Z=coordinates(H,ts)
    assert k not in complete or complete[k]==Z
    complete[k]=listed[k]=Z; unresolved[incident(k)]=False
print("Initial certified seeds/classes/patterns:",len(prior),len(complete),N-int(unresolved.sum()),flush=True)

def insert(B,x):
    while x:
        k=x.bit_length()-1
        if k not in B: B[k]=x; return
        x^=B[k]
@lru_cache(maxsize=140000)
def sc(z,p):
    assert z
    if not p: return int(z<0)
    v=0
    while z%p==0: z//=p; v^=1
    if p==2: return v | (((z-1)//2%2)<<1) | (((z*z-1)//8%2)<<2)
    return v | (int(pow(z%p,(p-1)//2,p)!=1)<<1)
def hil(a,b,p):
    if not p: return a&b
    if p==2: return ((a>>1 & b>>1)^(a & b>>2)^(a>>2 & b))&1
    return ((a&b&((p-1)//2))^(a & b>>1)^(a>>1 & b))&1
def descent(H):
    fs=list(map(fac,H[1:]))
    c=prod(p**(max(v)+(sum(v)-max(v))%2) for p in set().union(*fs)
           for v in [[f.get(p,0) for f in fs]])
    E=[-c//h for h in H[1:]]; dif=[fac(e-f) for e,f in combinations(E,2)]
    S=sorted({2}.union(*dif)); G=[-1]+S; m=len(G); rows={}
    for p in [0]+S:
        B={}; dim=2 if not p else 6 if p==2 else 4
        def add(V): insert(B,sum(v<<(3*i) for i,v in enumerate(V)))
        for i,e in enumerate(E):
            V=[sc(e-f,p) if j!=i else 0 for j,f in enumerate(E)]
            V[i]=reduce(xor,V); add(V)
        if p and len(B)<dim:
            depth=max(f.get(p,0) for f in dif)
            def candidates():
                yield from range(-12,33)
                for k in range(depth+4):
                    pk=p**k
                    for e in E:
                        for u in range(1,max(9,2*p+1)):
                            if u%p:
                                yield e+pk*u
                                yield e-pk*u
            seen=set(E)
            for x in candidates():
                if x in seen: continue
                seen.add(x); V=[sc(x-e,p) for e in E]
                if not reduce(xor,V): add(V)
                if len(B)==dim: break
        assert len(B)<=dim
        A=[sc(g,p) for g in G]
        table=[sum(hil(a,v,p)<<i for i,a in enumerate(A)) for v in range(8)]
        for b in B.values():
            v4=(b>>12)&7
            insert(rows,sum(table[((b>>(3*j))&7)^v4]<<(j*m) for j in range(4)))
    ub=4*m-len(rows)-4
    assert ub>=0
    if ub>1: return ub,c,G,None
    els=[0]
    for i in range(4*m):
        if i not in rows:
            x=1<<i
            for k in sorted(rows): x|=((rows[k]&x).bit_count()%2)<<k
            assert not any((v&x).bit_count()%2 for v in rows.values())
            els += [v^x for v in els]
    assert len(els)==2**(4+ub)
    D=[]
    for x in els:
        s=[(x>>(i*m))%2**m for i in range(4)]
        D.append(s+[reduce(xor,s)])
    return ub,c,G,D

# Find known points in x=1/T coordinates. This height is NOT an exclusion.
B=112
aa,bb=zip(*((a,b) for b in range(1,B+1) for a in range(-B,B+1) if gcd(a,b)==1))
aa=np.array(aa); bb=np.array(bb)
chi={}; rx={}; normchi={}
for p in good:
    ch=np.array([0]+[1 if pow(i,(p-1)//2,p)==1 else -1 for i in range(1,p)],dtype=np.int8)
    chi[p]=ch
    inverses=np.array([0]+[pow(i,-1,p) for i in range(1,p)])
    rx[p]=np.where(bb%p,aa*inverses[bb%p]%p,p).astype(np.uint8)
    a=np.arange(p)[:,None]; b=np.arange(p)[None,:]; ns=int(np.flatnonzero(ch==-1)[0])
    normchi[p]=[ch[((1+h*a)**2-ns*(h*b)**2)%p] for h in range(29)]
def known(H):
    keep=np.ones(len(aa),dtype=bool)
    for p in good:
        if len(set(h%p for h in H))<6: continue
        ch=chi[p]; f=np.ones(p,dtype=np.int8)
        for h in H[1:]: f*=ch[(1+h*np.arange(p))%p]
        keep &= np.r_[f>=0,True][rx[p]]
    points={None,F(0)}|{-F(1,h) for h in H[1:]}
    for i in np.flatnonzero(keep):
        a,b=int(aa[i]),int(bb[i])
        z=b*prod(b+a*h for h in H[1:])
        if z>=0 and isqrt(z)**2==z: points.add(F(a,b))
    return points

def logarithm(H,p,n):
    # P=(0,1). n=#J(F_p)/8 kills J(F_p), since full J[2] is rational.
    # Work in L((n+4)O) with vanishing at two chosen branch points e,o.
    # The unique section up to scalar vanishing to order n at P has two
    # residual zeros reducing to e,o. Their displacements give log(nP)/p.
    M=p*p; e,o=[-pow(h,-1,M)%M for h in H[1:3]]
    f=[1]
    for h in H[1:]: f=[(a+h*b)%M for a,b in zip(f+[0],[0]+f)]
    y=[1]; half=pow(2,-1,M)
    for i in range(1,n):
        y.append(((f[i] if i<len(f) else 0)-sum(y[j]*y[i-j] for j in range(1,i)))*half%M)
    # Padé reduction: U + y*V/((x-e)(x-o)) vanishes to order n.
    u=(n+4)//2-1; v=n+1-u
    t=[]; inv0=pow(e*o,-1,M)
    for i in range(n):
        t.append((y[i]+((e+o)*t[i-1] if i else 0)-(t[i-2] if i>=2 else 0))*inv0%M)
    coeff=np.r_[np.zeros(v,dtype=np.int64),np.array(t,dtype=np.int64)]
    A=coeff[v+np.arange(u,n)[:,None]-np.arange(v)[None,:]].copy()
    orig=A.copy(); r=0; piv=[]
    for j in range(v):
        if r==v-1: break
        ii=np.flatnonzero(A[r:,j]%p)
        if not len(ii): continue
        i=r+int(ii[0]); A[[r,i]]=A[[i,r]]
        A[r]=A[r]*pow(int(A[r,j]),-1,M)%M
        A[r+1:]=(A[r+1:]-A[r+1:,j,None]*A[r])%M
        piv.append(j); r+=1
    if r!=v-1: return 0,0
    free,=set(range(v))-set(piv); V=np.zeros(v,dtype=np.int64); V[free]=1
    for i in range(r-1,-1,-1): V[piv[i]]=-int(A[i]@V)%M
    assert np.all(orig@V%M==0)
    U=(-np.convolve(V,t)[:u])%M
    def ev(C,z):
        s=0
        for a in reversed(C): s=(s*z+int(a))%M
        return s
    l0=l1=0
    for a,b in ((e,o),(o,e)):
        z=ev(V,a); der=(a-b)*ev(U,a)%p
        if z%p or not der: return 0,0
        s=z//p*pow(der,-1,p)%p
        l0+=s; l1+=s*a
    return l0%p,l1%p

def chab(H,ub,c,G,D):
    pts=known(H); branches={None}|{-F(1,h) for h in H[1:]}
    extra=tuple(sorted(1/x for x in pts if x not in branches and x))
    remain=D[:]
    for p in good:
        if len({h%p for h in H})!=6: continue
        ch=chi[p]; roots=[-pow(h,-1,p)%p for h in H[1:]]
        disk=[(None,0,True)]; n1=1
        for x in range(p):
            signs=[int(ch[c*(x-e)%p]) for e in roots]
            branch=0 in signs
            if branch: signs[signs.index(0)]=prod(t for t in signs if t)
            if prod(signs)<0: continue
            n1+=1 if branch else 2
            disk.append((x,sum((z<0)<<i for i,z in enumerate(signs)),branch))
        count=Counter()
        for x in pts:
            s=None if x is None or x.denominator%p==0 else x.numerator*pow(x.denominator,-1,p)%p
            count[s]+=1 if x in branches else 2
        v=sum((int(ch[g%p])<0)<<i for i,g in enumerate(G))
        masks=[sum(((a&v).bit_count()%2)<<i for i,a in enumerate(d)) for d in remain]
        allm={m for x,m,b in disk}
        if not allm.intersection(masks): return True,extra
        l0=l1=0
        # A zero log residue is inconclusive, never an exclusion.
        if ub and p<=29:
            f2=np.ones((p,p),dtype=np.int8)
            for h in H[1:]: f2*=normchi[p][h]
            n2=p*p+1+int(f2.sum())
            order=(n1*n1+n2)//2-p
            assert (n1*n1+n2)%2==0 and order%16==0
            l0,l1=logarithm(H,p,order//8)
        unsafe=set()
        for x,m,b in disk:
            if ub and not (l0 or l1):
                unsafe.add(m); continue
            vanish=bool(ub and ((l0 if x is None else l1-l0*x)%p==0))
            # For p>=7, order 0, 1 or 2 gives at most order+1 rational
            # points per residue disk. Both signs share the x-coordinate.
            bound=1+vanish*(2 if b else 1)
            if count[x]<bound*(1 if b else 2): unsafe.add(m)
        remain=[d for d,m in zip(remain,masks) if m in unsafe]
        if not remain: return True,extra
    return False,extra

heap=[(-int(unresolved[incident(k)].sum()),rep[k][-1],rep[k],k) for k in rep if k not in complete]
heapify(heap)
outcomes=Counter(); ranks=Counter(); tested=0; marginal=None
# Keep enough time to transport all lists and certify actual integer windows.
while heap and monotonic()-starttime<235 and tested<5000:
    neg,span,H,k=heappop(heap)
    gain=int(unresolved[incident(k)].sum())
    if not gain: continue
    if gain < -neg:
        heappush(heap,(-gain,span,H,k)); continue
    marginal=gain; tested+=1
    ub,c,G,D=descent(H); ranks[ub]+=1
    if ub>1:
        outcomes["rank bound above one"]+=1
    else:
        done,extra=chab(H,ub,c,G,D)
        listed[k]=coordinates(H,extra)
        if done:
            outcomes["complete"]+=1; complete[k]=listed[k]; unresolved[incident(k)]=False
        else: outcomes["partial"]+=1
    if tested%500==0:
        print("Processed, new complete, covered patterns, marginal:",tested,outcomes["complete"],
              N-int(unresolved.sum()),gain,flush=True)

def hits(a,q):
    return tuple(i for i in range(57) if (z:=a+q*i)>=0 and isqrt(z)**2==z)
def windows(a,q,span):
    return ((a+j*q,q) for j in range(span-56,1))
eligible={}; nd=Counter(); maxden=1; large={}; fromsix=set()
for S,(k,H,b,d) in raw.items():
    if k not in listed: continue
    X=inv(mods[H][1]); ok=[]
    for u in listed[k]:
        z=mob(X,u)
        if z is None: continue
        T=-d*z-b; a,q=T.numerator,T.denominator
        maxden=max(maxden,q)
        if q>10000:
            nd[q]+=1
            for w in windows(a,q,S[-1]):
                if w not in large: large[w]=hits(*w)
        if all((v:=a+q*h)>=0 and isqrt(v)**2==v for h in S):
            ok.append((a,q)); fromsix.update(windows(a,q,S[-1]))
    if ok and k in complete: eligible[S]=tuple(ok)

actual_patterns=set(); actual_windows=set()
# Generate all anchored seven-hit patterns extending a realizable certified
# sextuple, so a curve point with square product alone never counts as a hit.
for S,aps in eligible.items():
    for a,q in aps:
        for j in range(S[-1]-28,29):
            if j in S: continue
            z=a+j*q
            if z<0 or isqrt(z)**2!=z: continue
            lo=min(0,j); P=tuple(sorted(x-lo for x in (*S,j)))
            if P[-1]<=28:
                actual_patterns.add(P)
                actual_windows.update(windows(a+q*lo,q,P[-1]))
allwin={w:hits(*w) for w in fromsix|set(large)}
benchmark=hits(1,24)
print("New ranked classes tested, rank-bound histogram, outcomes, last marginal coverage:",
      tested,dict(sorted(ranks.items())),dict(outcomes),marginal)
print("Total certified projective classes, affine sextuples, translated sextuples:",
      len(complete),sum(k in complete for k,M in mods.values()),sum(v[0] in complete for v in raw.values()))
print("Certified subset present / absent among all seven-hit patterns:",N-int(unresolved.sum()),int(unresolved.sum()))
print("Covered patterns admitting seven normalized hits; associated windows:",len(actual_patterns),len(actual_windows))
print("Maximum denominator across transported listed points, including partial lists:",maxden)
print("Large denominators and multiplicities; 57-term windows:",sorted(nd.items()),len(large))
print("Windows from any listed six genuine hits, or any listed q>10000; max:",len(allwin),max(map(len,allwin.values()),default=None))
print("Benchmark and strict wins:",benchmark,[(a,q,h) for (a,q),h in sorted(allwin.items()) if len(h)>len(benchmark)])
print("Digest of sorted certified representatives:",sha256(repr(sorted(rep[k] for k in complete)).encode()).hexdigest())
```
