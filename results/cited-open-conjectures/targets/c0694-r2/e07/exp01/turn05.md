```python
from itertools import permutations, combinations
from functools import lru_cache
from collections import Counter
from fractions import Fraction as F
from math import lcm, isqrt
from time import monotonic
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Compress the already feasible orbit-column certificate: look for four
# generated packing columns with small rational weights, then certify their
# extension to the same 772 coverage equations. No old moments are fixed.
start=monotonic()
def log(*a): print(round(monotonic()-start,2),*a,flush=True)
I=bytes(range(16)); swaps=list(combinations(I,2))
T4=((5,),(4,2),(3,3),(3,2,2),(2,2,2,2))
def mul(a,b): return bytes(b[i] for i in a)
def inv(a): return bytes(sorted(range(len(a)),key=a.__getitem__))
def swap(a,ij):
    b=bytearray(a); i,j=ij; b[i],b[j]=b[j],b[i]; return bytes(b)
@lru_cache(120000)
def typ(a):
    mask=0; ls=[]
    for i,x in enumerate(a):
        if i!=x and not mask>>i&1:
            j=i; k=0
            while not mask>>j&1:
                mask|=1<<j; j=a[j]; k+=1
            ls.append(k)
    return tuple(sorted(ls,reverse=True))
def rep(t):
    x=bytearray(I); j=0
    for k in t: x[j:j+k]=[*range(j+1,j+k),j]; j+=k
    return bytes(x)
@lru_cache(50000)
def lengths(a):
    L=[1]*len(a)
    for i in range(len(a)):
        if a[i]!=i and L[i]==1:
            C=[i]; j=a[i]
            while j!=i: C.append(j); j=a[j]
            for j in C: L[j]=len(C)
    return L
@lru_cache(150000)
def key(a,b):
    left={i for i in I if a[i]!=i or b[i]!=i}; parts=[]
    la,lb=lengths(a),lengths(b)
    while left:
        u=left.pop(); C=[u]
        for j in C:
            for v in (a[j],b[j]):
                if v in left: left.remove(v); C.append(v)
        m=min((la[j],lb[j]) for j in C); best=None
        for j in C:
            if (la[j],lb[j])!=m: continue
            lab=[-1]*16; lab[j]=0; order=[j]; code=bytearray()
            for u in order:
                for v in (a[u],b[u]):
                    if lab[v]<0: lab[v]=len(order); order.append(v)
                    code.append(lab[v])
            if best is None or code<best: best=code
        parts.append(bytes(best))
    return tuple(sorted(parts))
@lru_cache(None)
def fold(k):
    a=bytearray(I); b=bytearray(I); d=0
    for c in k:
        for i in range(len(c)//2): a[d+i]=d+c[2*i]; b[d+i]=d+c[2*i+1]
        d+=len(c)//2
    P=[I,bytes(a),bytes(b)]; K=[]
    for i in range(3):
        v=inv(P[i]); x=mul(P[(i+1)%3],v); y=mul(P[(i+2)%3],v)
        K.extend((key(x,y),key(y,x)))
    return min(K)
R=[]
for t in ((),)+T4:
    y=rep(t); yi=inv(y); layer=[I]
    for d in (1,2,3):
        nxt={}
        for g in layer:
            for ij in swaps:
                h=swap(g,ij)
                if sum(k-1 for k in typ(h))==d: nxt.setdefault(key(y,h),h)
        layer=nxt.values()
    for g in layer:
        r=Counter()
        for ij in swaps:
            z=swap(g,ij); zt=typ(z)
            if zt not in T4: continue
            if not t or y==z: v=(1,zt)
            elif typ(mul(z,yi)) in ((3,),(2,2)): continue
            else: v=(2,fold(key(y,z)))
            r[v]+=1
        r[(1,t)]-=1; R.append({v:c for v,c in r.items() if c})
raw=R
assert len(raw)==772
R=list({tuple(sorted(r.items())):r for r in raw if r}.values())
V=sorted(set().union(*(r.keys() for r in R))-{(1,())}); vid={v:i for i,v in enumerate(V)}
S=np.array(list(permutations(range(7))),np.uint8)
E=S[sum((S[:,i]>S[:,j]).astype(int) for i,j in combinations(range(7),2))%2==0]
n=len(E); powers=7**np.arange(7,dtype=np.int32)
idx=np.full(7**7,-1,np.int16); idx[E@powers]=np.arange(n)
ei=np.argsort(E,axis=1); si=np.argsort(S,axis=1)
rel=np.empty((n,n),np.int16); conj=np.empty((n,len(S)),np.int16)
for i,e in enumerate(E):
    rel[i]=idx[ei[i][E]@powers]
    conj[i]=idx[np.take_along_axis(S,e[si],axis=1)@powers]
ts=sorted(set(typ(bytes(e)) for e in E)); ty=np.array([ts.index(typ(bytes(e))) for e in E])
badtypes=[ts.index(t) for t in ((),(3,),(2,2))]
bad=np.isin(ty,badtypes); ok=~bad[rel]
orb=np.full((n,n),-2,np.int16); orb[(~ok)|bad[:,None]|bad[None,:]]=-1
keys=[]; oid={}
for i in range(n):
    for j in np.flatnonzero(orb[i]==-2):
        if orb[i,j]!=-2: continue
        k=fold(key(bytes(E[i])+I[7:],bytes(E[j])+I[7:]))
        if k not in oid: oid[k]=len(keys); keys.append(k)
        a,b=conj[i],conj[j]
        for x,y in ((a,b),(rel[a,0],rel[a,b]),(rel[b,0],rel[b,a])):
            orb[x,y]=orb[y,x]=oid[k]
assert orb.min()==-1 and np.array_equal(orb,orb.T)
mult=np.bincount(orb[orb>=0],minlength=len(keys)); classsz=np.bincount(ty)
U=np.flatnonzero((E[:,5]==5)|(E[:,6]==6))
assert len(U)==660
rng=np.random.default_rng(763982); Ds=[[]]
while len(Ds)<100:
    h=int(rng.integers(13,32)); mask=np.ones(n,bool); D=[]
    for i in rng.permutation(n):
        if mask[i]:
            D.append(int(i)); mask &= ok[i]
            if len(D)==h: break
    Ds.append(sorted(D))
pairs=[]; triples=[]
for D in Ds:
    D=np.array(D,int); h=len(D); aa,bb=np.triu_indices(h,1)
    pairs.append(np.bincount(ty[rel[D[aa],D[bb]]],minlength=len(ts)))
    assert not np.any(pairs[-1][badtypes])
    zz=np.zeros(len(keys),int)
    for p in range(h-2):
        x=rel[D[p],D[p+1:]]; a,b=np.triu_indices(len(x),1)
        zz+=np.bincount(orb[x[a],x[b]],minlength=len(keys))
    triples.append(zz)
pairs=np.array(pairs); triples=np.array(triples); lens=np.array(list(map(len,Ds)))
pc={t:[F(2*int(v),21*int(classsz[ts.index(t)])) for v in pairs[:,ts.index(t)]] for t in T4[:4]}
def intvec(row):
    d=lcm(*(x.denominator for x in row)); v=np.array([int(x*d) for x in row],np.int64)
    return v//np.gcd.reduce(abs(v))
r1=[48*a+66*b-1 for a,b in zip(pc[(5,)],pc[(4,2)])]
r2=[6*a+33*b+22*c+55*d-1 for a,b,c,d in zip(*(pc[t] for t in T4[:4]))]
coords=np.column_stack([lens-21,intvec(r1),intvec(r2)])
cross=np.cross(coords[:,None,:],coords[None,:,:])
det=cross@coords.T
candidates=[]
for i in range(97):
    for j in range(i+1,98):
        k,l=np.triu_indices(99-j,1); k+=j+1; l+=j+1
        C=np.array([det[j,k,l],-det[i,k,l],det[i,j,l],-det[i,j,k]]).T
        ix=np.flatnonzero(np.all(C>0,axis=1)|np.all(C<0,axis=1))
        if not len(ix): continue
        H=np.abs(C[ix]); H//=np.gcd.reduce(H,axis=1)[:,None]
        sums=H.sum(axis=1)
        for ii in np.argsort(sums)[:3]:
            x=ix[ii]; candidates.append((int(sums[ii]),(i,j,int(k[x]),int(l[x])),tuple(map(int,H[ii]))))
candidates.sort()
log("rank-four pack mixtures to try",len(candidates),"smallest weight denominator",candidates[0][0])
linked={}
for j,(level,k) in enumerate(V):
    if level==1 and k in ts: linked[j]=(2,pairs[:,ts.index(k)],int(classsz[ts.index(k)]))
    if level==2 and k in oid: linked[j]=(6,triples[:,oid[k]],int(mult[oid[k]]))
free=np.array([j for j in range(len(V)) if j not in linked])
Z=np.zeros((len(R),len(V)),np.int64); rhs0=np.zeros(len(R),np.int64)
for i,r in enumerate(R):
    for v,c in r.items():
        if v==(1,()): rhs0[i]=-c
        else: Z[i,vid[v]]=c
Zs=sparse.csr_matrix(Z); Zf=sparse.csc_matrix(Z[:,free])
sc=np.array([120.**(-V[j][0]) for j in free])
A=Zf.multiply(sc[None,:]).tocsc()
for attempt,(sw,inds,ww) in enumerate(candidates[:1000]):
    aa=list(inds)
    fixed={j:F(f*sum(w*int(c[ii]) for ii,w in zip(aa,ww)),21*d*sw)
           for j,(f,c,d) in linked.items()}
    dd=lcm(*(x.denominator for x in fixed.values()))
    xf=np.zeros(len(V),dtype=np.int64)
    for j,x in fixed.items(): xf[j]=int(x*dd)
    b=rhs0*dd-Zs@xf
    res=linprog(np.zeros(len(free)),A_eq=120*A,b_eq=120*(b/dd),method='highs-ds')
    if res.success: break
    if monotonic()-start>175: break
if not res.success:
    print("No compressed witness in attempted batch;",attempt+1,"tried. Turn 4 remains exact.")
else:
    ix=np.flatnonzero(res.x>1e-8); B=Z[:,free[ix]]; m,s=B.shape
    log("four-column witness candidate",attempt,sw,inds,ww,"free support",s)
    def factor(B,p):
        LU=(B%p).astype(np.int32); rr=np.arange(m); ui=[]
        for k in range(s):
            nz=np.flatnonzero(LU[k:,k])
            if not len(nz): return None
            t=k+nz[0]
            if t!=k:
                LU[[k,t]]=LU[[t,k]]; rr[[k,t]]=rr[[t,k]]
            d=pow(int(LU[k,k]),-1,p); ui.append(d)
            f=LU[k+1:,k]*d%p
            LU[k+1:,k+1:]=(LU[k+1:,k+1:]-f[:,None]*LU[k,k+1:])%p
            LU[k+1:,k]=f
        return LU[:s].astype(np.int64),rr[:s],ui
    for p in (32749,32719,32003):
        fact=factor(B,p)
        if fact is not None: break
    assert fact is not None
    LU,rr,ui=fact
    def digit(r):
        y=np.array(r[rr]%p,dtype=np.int64)
        for k in range(s): y[k]=(y[k]-LU[k,:k]@y[:k])%p
        for k in reversed(range(s)): y[k]=((y[k]-LU[k,k+1:]@y[k+1:])%p)*ui[k]%p
        return y
    def reconstruct(a,M):
        bound=isqrt(M//2); r0,r1=M,a; t0,t1=0,1
        while r1>bound:
            q,rem=divmod(r0,r1); r0,r1=r1,rem; t0,t1=t1,t0-q*t1
        if abs(t1)>bound or t1==0: return None
        f=F(r1,t1)
        return f if (a*f.denominator-f.numerator)%M==0 else None
    Bs=sparse.csr_matrix(B); r=b.copy(); Q=1; xs=[0]*s
    for step in range(1,385):
        h=digit(r); diff=r-Bs@h
        assert np.all(diff%p==0)
        r=diff//p; xs=[x+Q*int(a) for x,a in zip(xs,h)]; Q*=p
        if step not in (4,8,16,24,32,48,64,96,128,192,256,384): continue
        fs=[reconstruct(x,Q) for x in xs]
        if None in fs: continue
        den=lcm(*(x.denominator for x in fs)); nums=[int(x*den) for x in fs]
        if all(sum(nums[j]*int(c) for j,c in zip(Bs.indices[lo:hi],Bs.data[lo:hi]))==int(bb)*den
               for bb,lo,hi in zip(b,Bs.indptr,Bs.indptr[1:])): break
    else: raise RuntimeError("no rational reconstruction")
    assert min(fs)>0
    out={v:fixed.get(j,F(0)) for j,v in enumerate(V)}; out[(1,())]=F(1)
    for j,x in zip(free[ix],fs): out[V[j]]=x/dd
    assert all(sum(out[v]*c for v,c in row.items())==0 for row in raw)
    assert sum(ww)==sw and sum(len(Ds[i])*w for w,i in zip(ww,inds))==21*sw
    hist=Counter()
    for i,w in zip(inds,ww):
        D=Ds[i]; P=E[D]; print("PACK",i,"weight",F(w,sw),"lex indices",D)
        for a,b1 in permutations(range(7),2):
            for u,v in permutations(range(7),2):
                size=int(np.count_nonzero((P[:,a]==u)|(P[:,b1]==v)))
                hist[size]+=F(w,sw*42**2)
    assert sum(hist.values())==1 and sum(k*v for k,v in hist.items())==F(11,2)
    log("EXACT",len(raw),"zero residuals; nonnegative; denominator digits",
        len(str(lcm(*(x.denominator for x in out.values())))),"rank",s,"mod",p)
    print("FREE SUPPORT (bit j in full sorted coordinate list)",
          format(sum(1<<int(j) for j in free[ix]),'x'))
    print("one-center moments",[str(out[1,t]) for t in T4])
    print("empty probability",hist[0],"range of union sizes",min(hist),max(hist))
```
