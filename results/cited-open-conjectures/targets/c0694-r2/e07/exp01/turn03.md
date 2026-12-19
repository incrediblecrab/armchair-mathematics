```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from importlib.util import find_spec
from time import monotonic
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

start=monotonic()
def log(*args): print(round(monotonic()-start,1),*args,flush=True)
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
    for k in t:
        x[j:j+k]=[*range(j+1,j+k),j]; j+=k
    return bytes(x)
@lru_cache(40000)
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
def coverage():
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
    assert len(R)==772
    return list({tuple(sorted(r.items())):r for r in R if r}.values())
R=coverage()
V=sorted(set().union(*(r.keys() for r in R))-{(1,())}); vid={v:i for i,v in enumerate(V)}
log("coverage",len(R),len(V),"flint",find_spec("flint") is not None)

S=np.array(list(permutations(range(7))),np.uint8)
E=S[sum((S[:,i]>S[:,j]).astype(int) for i,j in combinations(range(7),2))%2==0]
n=len(E); powers=7**np.arange(7,dtype=np.int32)
idx=np.full(7**7,-1,np.int16); idx[E@powers]=np.arange(n)
ei=np.argsort(E,axis=1); si=np.argsort(S,axis=1)
rel=np.empty((n,n),np.int16); conj=np.empty((n,len(S)),np.int16)
for i,e in enumerate(E):
    rel[i]=idx[ei[i][E]@powers]
    conj[i]=idx[np.take_along_axis(S,e[si],axis=1)@powers]
assert rel.min()==conj.min()==0 and np.all(rel.diagonal()==0)
ts=sorted(set(typ(bytes(e)) for e in E)); ty=np.array([ts.index(typ(bytes(e))) for e in E])
bad=np.isin(ty,[ts.index(t) for t in ((),(3,),(2,2))]); ok=~bad[rel]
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
log("A7 triple orbits",len(keys),"union conflict edges",(np.count_nonzero(~ok[np.ix_(U,U)])-660)//2)

# A packing column denotes its full translation/relabeling average on A7,
# restricted to U. Repeated-point triple moments are the pair/single moments.
links=[]; denom=[]
for j,(level,k) in enumerate(V):
    if level==1 and k in ts:
        links.append((j,level,ts.index(k))); denom.append(n*classsz[ts.index(k)])
    if level==2 and k in oid:
        links.append((j,level,oid[k])); denom.append(n*int(mult[oid[k]]))
log("links",Counter(v[1] for v in links))
L=len(links)
M=sparse.lil_matrix((len(R)+2+L,len(V))); rhs=np.zeros(M.shape[0])
for i,r in enumerate(R):
    for v,c in r.items():
        if v==(1,()): rhs[i]=-c
        else: M[i,vid[v]]=c/120**v[0]
    scale=120 if rhs[i]==0 else 1
    M[i]*=scale; rhs[i]*=scale
rhs[len(R):len(R)+2]=1
for i,(j,lev,k) in enumerate(links): M[len(R)+2+i,j]=1
M=M.tocsc()
li1=np.array([k for j,l,k in links if l==1]); li2=np.array([k for j,l,k in links if l==2])
assert all(l==1 for j,l,k in links[:len(li1)])
factors=np.array([120**(l+1)*(2 if l==1 else 6)/d for (j,l,k),d in zip(links,denom)])
rng=np.random.default_rng(763982)
columns=[]; packs=[]
def add(D):
    D=np.array(sorted(D),int); h=len(D); aa,bb=np.triu_indices(h,1)
    pairs=np.bincount(ty[rel[D[aa],D[bb]]],minlength=len(ts))
    assert not np.any(pairs[badtypes])
    triples=np.zeros(len(keys),int)
    for p in range(h-2):
        x=rel[D[p],D[p+1:]]; a,b=np.triu_indices(len(x),1)
        triples+=np.bincount(orb[x[a],x[b]],minlength=len(keys))
    col=np.r_[1,h/21,-factors*np.r_[pairs[li1],triples[li2]]]
    columns.append(col); packs.append(D)
badtypes=[ts.index(t) for t in ((),(3,),(2,2))]
add([])
for target in (100,400,1200):
    while len(packs)<target:
        h=int(rng.integers(13,32)); mask=np.ones(n,bool); D=[]
        for i in rng.permutation(n):
            if mask[i]:
                D.append(i); mask &= ok[i]
                if len(D)==h: break
        add(D)
    C=sparse.vstack((sparse.csc_matrix((len(R),len(columns))),sparse.csc_matrix(np.array(columns).T)),format='csc')
    A=sparse.hstack((M,C),format='csc')
    log("solving",target,"shape",A.shape,"nnz",A.nnz)
    res=linprog(np.zeros(A.shape[1]),A_eq=A,b_eq=rhs,method='highs-ds',
                options={'time_limit':max(4,min(40,275-(monotonic()-start)))})
    log(res.status,res.message)
    if res.success:
        w=res.x[len(V):]; active=np.flatnonzero(w>1e-9)
        log("floating support",len(active),"moment support",np.count_nonzero(res.x[:len(V)]>1e-9),
            "resid",np.max(abs(A@res.x-rhs)),"min active",w[active].min())
        print("active pack indices",active.tolist(),flush=True)
        print("q5 / q42",res.x[vid[1,(5,)]]/120,res.x[vid[1,(4,2)]]/120,flush=True)
        break
    if monotonic()-start>252: break
```
