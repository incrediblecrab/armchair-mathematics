```python
import itertools, math, shutil, time
from collections import Counter
import numpy as np

start=time.monotonic()
print("compiler",shutil.which("g++") or shutil.which("clang++"),flush=True)
H=np.array([[(m>>i)&1 for i in range(5)] for m in range(32)],dtype=np.int32)
one=[1,2,4,8,16]
def rect(X): return H@X@H.T
perms=list(itertools.permutations(range(5)))
maps=np.array([[sum((m>>p[i]&1)<<i for i in range(5)) for m in range(32)] for p in perms])
weights=np.array([1,32,1024,32768,1048576])
def codes(rows): return np.sort(maps[:,rows],axis=1)@weights
def transpose(rows): return tuple(sum((v>>j&1)<<i for i,v in enumerate(rows)) for j in range(5))
reps=set()
for v in itertools.combinations_with_replacement(range(32),5):
    if sum(m.bit_count() for m in v)!=17: continue
    a=int(codes(v).min())
    if a==int(weights@v): reps.add(min(a,int(codes(transpose(v)).min())))
def rows_of(a): return tuple((a>>(5*i))&31 for i in range(5))
def orbit(v):
    codeset=set(codes(v).tolist())|set(codes(transpose(v)).tolist())
    return sum(math.factorial(5)//math.prod(math.factorial(t) for t in Counter(rows_of(a)).values()) for a in codeset)
sizes={a:orbit(rows_of(a)) for a in sorted(reps)}
assert sum(sizes.values())==math.comb(25,17)
print("canonical supports",len(reps),"labeled supports",sum(sizes.values()),flush=True)
def comps(n,k):
    if k==1: yield (n,); return
    for i in range(n+1):
        for v in comps(n-i,k-1): yield (i,)+v
V=np.array([-1,1,1,1,-2]); A=np.array([[0,0,0],[0,1,1],[1,0,1],[1,1,0],[1,1,1]])
U=[]; scal=[]
for t in range(16):
    v=t*V%16
    for z in comps((96-v.sum())//16,5):
        U.append(v+16*np.array(z)); scal.append(t)
U=np.stack(U).astype(np.int32); T=U@H.T; scal=np.array(scal)
assert np.all(U@A%16==0) and np.all(U.sum(1)==96)
def fit(L,rows,cols):
    ri=np.flatnonzero((U<=L[one,31]).all(1))
    ci=np.flatnonzero((U<=L[31,one]).all(1))
    ri=ri[np.argsort(((U[ri]-rows*96/186)**2).sum(1))]
    ci=ci[np.argsort(((U[ci]-cols*96/186)**2).sum(1))]
    for div in (16,8,1):
        rr=ri[scal[ri]%div==0]; cc=ci[scal[ci]%div==0]
        if len(cc):
            tc=T[cc]
            for r in rr:
                good=np.all(tc<=(96+L-T[r,:,None]).min(0),axis=1)
                if good.any():
                    c=cc[good.argmax()]
                    assert np.all(T[r,:,None]+T[c,None,:]<=L+96)
                    return div,(int(r),int(c))
    return 0,None
def draw(rng,v,p):
    S=H[list(v)].copy()
    S=S[rng.permutation(5)][:,rng.permutation(5)]
    if rng.integers(2): S=S.T
    ix=rng.permutation(np.flatnonzero(S))
    B=np.zeros(25,dtype=int); B[ix[:p]]=1
    adds=np.repeat(ix[:p],2)
    if rng.integers(2):
        w=(rng.normal(size=(5,1))+rng.normal(size=(1,5))).ravel()
        add=adds[np.argsort(w[adds]+rng.normal(size=len(adds)))[-(35-p):]]
    else: add=rng.choice(adds,35-p,replace=False)
    np.add.at(B,add,1)
    D=np.zeros(25,dtype=int)
    np.add.at(D,rng.choice(np.repeat(ix,2+(B[ix]>0)),5,replace=False),1)
    B=B.reshape(5,5)
    M=4*B+3*S-D.reshape(5,5)
    assert M.sum()==186 and (M>0).sum()==17 and (M//4).sum()==35
    return S,B,M

# Bound every rectangle from the support and bins on ten vertex-cap totals.
# Use disjoint-union identities in both directions. No independence of cuts
# is assumed: every bound must hold simultaneously for every matrix in a box.
splits=[]
for a in range(1,32):
    b=a
    while b:
        c=a^b
        if b<c: splits.append((a,b,c))
        b=(b-1)&a
i,j,k=np.array(splits).T
def close1(l,u):
    np.maximum.at(l,i,l[j]+l[k]); np.minimum.at(u,i,u[j]+u[k])
    np.maximum.at(l,j,l[i]-u[k]); np.minimum.at(u,j,u[i]-l[k])
    np.maximum.at(l,k,l[i]-u[j]); np.minimum.at(u,k,u[i]-l[j])
def vertexbox(S,M,width):
    n=rect(S)
    lo=np.maximum(n,4*np.maximum.reduce([0*n,n-2,35-3*(17-n)])+3*n-np.minimum(5,3*n))
    hi=np.minimum(15*n,186-lo[::-1,31,None]+0*n) if False else 15*n
    hi=np.minimum(hi,186-(4*np.maximum.reduce([0*n,17-n-2,35-3*n])+3*(17-n)-np.minimum(5,3*(17-n))))
    lo[31,31]=hi[31,31]=186
    for l,u,tot in ((lo,hi,M.sum(1)),(lo.T,hi.T,M.sum(0))):
        l[one,31]=np.maximum(l[one,31],tot//width*width)
        u[one,31]=np.minimum(u[one,31],(tot//width+1)*width-1)
    for it in range(4):
        old=(lo.sum(),hi.sum())
        close1(lo,hi); close1(lo.T,hi.T)
        # Inclusion/exclusion of the two opposite corner rectangles.
        lo[:]=np.maximum(lo,lo[:,31,None]+lo[None,31,:]-186+lo[::-1,::-1])
        hi[:]=np.minimum(hi,hi[:,31,None]+hi[None,31,:]-186+hi[::-1,::-1])
        if old==(lo.sum(),hi.sum()): break
    return lo

rng=np.random.default_rng(692718)
keys=sorted(reps)
stats=Counter(); dist=Counter(); first={}; learned={}; badsupport=Counter()
for roundno in range(3):
    for a in keys:
        S,B,M=draw(rng,rows_of(a),15+roundno%3)
        E=rect(M)
        for width in (0,16,8,4,1):
            L=E if width==0 else vertexbox(S,M,width)
            assert np.all(L<=E)
            div,pair=fit(L,M.sum(1),M.sum(0))
            stats[width,div]+=1
            if pair: learned.setdefault(width,set()).add(pair)
            if div!=16 and width==0:
                dist[div]+=1; first.setdefault(div,(M.tolist(),None if not pair else (U[pair[0]].tolist(),U[pair[1]].tolist())))
            if not div and width==1: badsupport[a]+=1
    print("round",roundno+1,"seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>165: break
print("width, finest needed scalar class (16=both zero, 8=both multiples of 8, 1=general, 0=not covered):",sorted(stats.items()))
print("distinct pairs in each successful cover",[(w,len(s)) for w,s in learned.items()])
print("first actual matrices needing nonzero scalars and their witnesses",first)
print("unresolved even with exact ten vertex totals: count by canonical support",sorted(badsupport.items()))
```
