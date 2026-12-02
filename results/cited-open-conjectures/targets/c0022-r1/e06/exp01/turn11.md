```python
from collections import Counter, defaultdict
from itertools import combinations
from math import isqrt
from time import monotonic
import numpy as np
import sympy as sp
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
from sympy.combinatorics import Permutation, PermutationGroup

# Two additional sporadic sources, McL and Co3. On 23 points and 253 Witt
# heptads construct a two-graph. Its descendant at a point is the McL graph.
start = monotonic()
def perm(*cc):
    p = list(range(23))
    for c in cc:
        for i,j in zip(c,c[1:]+c[:1]): p[i-1]=j-1
    return tuple(p)
g=perm(list(range(1,24)))
h=perm([3,17,10,7,9],[4,13,14,19,5],[8,18,11,12,23],[15,20,22,21,16])
code=[0]
for j in range(12): code += [w^(0xc75<<j) for w in code]
blocks=sorted(w for w in code if w.bit_count()==7)
assert len(blocks)==253
idx={w:j+23 for j,w in enumerate(blocks)}
def induce(p):
    return np.array(list(p)+[idx[sum(1<<p[j] for j in range(23) if w>>j&1)]
                              for w in blocks],np.uint16)
M23=[induce(p) for p in (g,h)]
S=np.zeros((276,276),bool)
for j,w in enumerate(blocks,23):
    for i in range(23): S[i,j]=S[j,i]=bool(w>>i&1)
    for k,v in enumerate(blocks[:j-23],23): S[j,k]=S[k,j]=(w&v).bit_count()==1
assert all(np.array_equal(S[np.ix_(p,p)],S) for p in M23)
keep=np.delete(np.arange(276),22)
back=np.full(276,-1,int); back[keep]=np.arange(275)
D=(S^S[22,:,None]^S[22,None,:])[np.ix_(keep,keep)]
nn=np.stack([np.flatnonzero(row) for row in D])
assert nn.shape==(275,112)
cc=D.astype(np.int16)@D.astype(np.int16)
assert np.all(cc[D]==30) and np.all(cc[~D&~np.eye(275,dtype=bool)]==56)

def PG(gs):
    return PermutationGroup([Permutation(p.tolist()) for p in gs])
def small(stream,target):
    out=[]; H=None
    for p in stream:
        t=Permutation(p.tolist())
        if t.is_identity or (H is not None and H.contains(t)): continue
        out.append(p); H=PG(out)
        order=H.order()
        assert target%order==0,(target,order)
        if order==target: return out
    if target==1: return []
    raise AssertionError(("generators insufficient",target))
H=PermutationGroup([Permutation(list(g)),Permutation(list(h))]).stabilizer(22)
M22=small((back[induce(p.array_form)[keep]].astype(np.uint16) for p in H.generators),443520)

# Paired color refinement, individualizing one vertex when necessary.
nodes=0
def isom(A,B):
    global nodes
    nodes+=1
    while True:
        colors={}
        def refine(C):
            Z=np.column_stack((C,np.sort(C[nn],axis=1)))
            return np.fromiter((colors.setdefault(row.tobytes(),len(colors)) for row in Z),
                               np.int16,count=275)
        ncolors=len(set(A))
        a,b=refine(A),refine(B)
        counts=np.bincount(a,minlength=len(colors))
        if not np.array_equal(counts,np.bincount(b,minlength=len(colors))): return None
        A,B=a,b
        if ncolors==len(colors): break
    if len(colors)==275:
        p=np.argsort(B)[A]
        return p.astype(np.uint16) if np.array_equal(D[np.ix_(p,p)],D) else None
    cell=min((i for i in range(len(counts)) if counts[i]>1),key=lambda i:(counts[i],i))
    i=np.flatnonzero(A==cell)[0]
    aa=A.copy(); aa[i]=275
    for j in np.flatnonzero(B==cell):
        bb=B.copy(); bb[j]=275
        p=isom(aa,bb)
        if p is not None: return p
A=np.zeros(275,np.int16); B=A.copy()
A[0]=1; B[22]=1
p=isom(A,B)
assert p is not None and p[0]==22
McL=small(M22+[p[q[np.argsort(p)]] for q in M22],898128000)
def lift(q):
    p=np.arange(276,dtype=np.uint16)
    p[keep]=keep[q]
    return p
Co3=small(M23+[lift(q) for q in McL],495766656000)
print("McL graph parameters (275,112,30,56); isomorphism search nodes",nodes,
      "verified group orders",PG(McL).order(),PG(Co3).order(),flush=True)

# The actions below are generated from coset seeds, not assumed primitive or
# distance-transitive. A vertex is an ordered or unordered tuple of points.
def keys(X):
    return np.ascontiguousarray(X).view(np.dtype((np.void,X.shape[1]*2))).ravel()
def move(p,X,sort):
    Y=p[X]
    return np.sort(Y,axis=1) if sort else Y
def orbit(gg,seed,sort,cap):
    Y=np.asarray([sorted(seed) if sort else seed],np.uint16)
    while True:
        old=len(Y)
        Z=np.concatenate([Y]+[move(p,Y,sort) for p in gg])
        ii=np.unique(keys(Z),return_index=True)[1]
        Y=Z[ii]
        if len(Y)>cap: return None
        if len(Y)==old: return Y
def components(maps,n):
    if not maps: return np.arange(n)
    v=np.stack(maps,axis=1).astype(np.int32)
    ptr=np.arange(0,v.size+1,v.shape[1],dtype=np.int32)
    return connected_components(csr_matrix((np.ones(v.size,np.int8),v.ravel(),ptr),
                                           shape=(n,n)),directed=False)[1]
def layers(T):
    L=np.full(len(T),-1,int); L[0]=d=0; front=L==0
    while True:
        front=T[front].any(axis=0)&(L<0)
        if not front.any(): return L,d
        d+=1; L[front]=d
counts=defaultdict(Counter)
sources=defaultdict(list)
failures=[]
def scan(name,gg,order,seed,sort,tag):
    G=len(gg[0])
    cap=min(82000,isqrt(12*order))
    Y=orbit(gg,seed,sort,cap)
    if Y is None:
        print(name,tag,"orbit exceeds computational cap",cap,flush=True)
        return
    n=len(Y); K=keys(Y)
    assert order%n==0
    def images(p):
        kk=keys(move(p,Y,sort))
        out=np.searchsorted(K,kk)
        assert np.array_equal(K[out],kk)
        return out
    qq=[images(p) for p in gg]
    U=np.empty((n,G),np.uint16); U[0]=np.arange(G)
    seen=np.zeros(n,bool); seen[0]=True; Q=[0]
    for i in Q:
        for a,v in enumerate(qq):
            j=v[i]
            if not seen[j]:
                seen[j]=True; U[j]=gg[a][U[i]]; Q.append(j)
    assert len(Q)==n
    def schreier():
        for i in Q:
            for a,v in enumerate(qq):
                j=v[i]; z=gg[a][U[i]]
                if not np.array_equal(z,U[j]): yield np.argsort(U[j])[z].astype(np.uint16)
    stab=small(schreier(),order//n)
    raw=components([images(p) for p in stab],n)
    _,first,lab=np.unique(raw,return_index=True,return_inverse=True)
    orderidx=np.argsort(first); rr=first[orderidx]; row=np.argsort(orderidx)[lab]
    r=len(rr)
    print(name,tag,"degree,rank",n,r,flush=True)
    if not 6<=r<=12: return
    C=counts[name]
    C["eligible_actions"]+=1
    P=np.empty((r,r,r),np.int32)
    tr=[]
    for i,j in enumerate(rr):
        v=images(U[j])
        assert v[0]==j
        tr.append(int(row[np.flatnonzero(v==0)[0]]))
        P[:,i,:]=np.bincount(r*row+row[v],minlength=r*r).reshape(r,r)
    assert all(tr[tr[i]]==i for i in range(r))
    if any(tr[i]==i and layers(P[i])[1]==r-1 for i in range(1,r)):
        C["metric"]+=1; return
    unions=[()]
    for i in range(1,r):
        if tr[i]<i: continue
        atom=tuple(sorted({i,tr[i]}))
        unions += [I+atom for I in unions if len(I)+len(atom)<=r-5]
    for I in unions[1:]:
        C["unions"]+=1
        T=P[list(I)].sum(axis=0)
        L,d=layers(T)
        if (L<0).any(): C["disconnected"]+=1; continue
        if d<5: C["short"]+=1; continue
        M=np.stack([T[:,L==j].sum(axis=1) for j in range(d+1)],axis=1)
        V=[M[L==j][0] for j in range(d+1)]
        bad=next((j for j in range(d+1) if not (M[L==j]==V[j]).all()),None)
        if bad is not None:
            C["nonDR"]+=1
            if len(failures)<5:
                failures.append((name,tag,n,r,I,d,bad,np.unique(M[L==bad],axis=0).tolist()))
            continue
        b=tuple(int(V[j][j+1]) for j in range(d))
        c=tuple(int(V[j][j-1]) for j in range(1,d+1))
        C["DR"]+=1
        sources[b,c].append((name,tag,n,r,Y[0].tolist(),Y[rr[list(I)]].tolist()))
    print("Cumulative screen",name,dict(C),flush=True)

tasks=[]
for flag in (True,False):
    j=next(j for j in range(1,275) if D[0,j]==flag)
    for sort in (True,False):
        tasks.append(("McL",McL,898128000,(0,j),sort,("pair",flag,"unordered" if sort else "ordered")))
for sort in (True,False):
    tasks.append(("Co3",Co3,495766656000,(0,1),sort,("pair","unordered" if sort else "ordered")))
tasks.extend([("McL",McL,898128000,tuple(range(22)),True,"22-coclique"),
              ("Co3",Co3,495766656000,tuple(range(23)),True,"Witt 23-set")])
def clique(prefix,need):
    if len(prefix)==need: return prefix
    for v in range(prefix[-1]+1,275):
        if all(D[v,i] for i in prefix):
            a=clique(prefix+(v,),need)
            if a is not None: return a
cl=clique((0,),5)
assert cl is not None
tasks.append(("McL",McL,898128000,cl,True,"5-clique"))
tasks.append(("McL",McL,898128000,cl[:4],True,"4-clique"))
for ne in range(4):
    seed=next(c for c in combinations(range(275),3) if c[0]==0 and
              sum(int(D[i,j]) for i,j in combinations(c,2))==ne)
    tasks.append(("McL",McL,898128000,seed,True,("triple",ne)))
for task in tasks:
    if monotonic()-start>235:
        print("Time cutoff before",task[-1],flush=True); break
    scan(*task)

def certificate(b,c):
    x=sp.Symbol("x"); d,k=len(b),b[0]
    b,c=b+(0,),(0,)+c
    one=sp.Poly(1,x,domain=sp.QQ)
    lin=lambda v:sp.Poly(x-v,x,domain=sp.QQ)
    u=[one,lin(0).mul_ground(sp.Rational(1,k))]
    prev,chi=one,lin(0)
    for j in range(1,d+1):
        p=lin(k-b[j]-c[j])
        prev,chi=chi,p*chi-b[j-1]*c[j]*prev
        if j<d: u.append((p*u[-1]-c[j]*u[-2]).mul_ground(sp.Rational(1,b[j])))
    iso=chi.intervals(eps=sp.Rational(1,10**10))
    assert len(iso)==d+1 and all(m==1 for _,m in iso)
    lo,hi=iso[-2][0]
    f,=[v for v,_ in chi.factor_list()[1]
        if (v.eval(lo)==0 if lo==hi else v.count_roots(lo,hi))]
    def delta(i,j):
        p=(i*i*(one-u[j])-j*j*(one-u[i])).rem(f)
        if p.degree()<=0 or lo==hi: return p.eval(lo)
        l,h=lo,hi
        while True:
            a=b=0
            for z in p.all_coeffs():
                v=a*l,a*h,b*l,b*h
                a,b=min(v)+z,max(v)+z
            if a>0 or b<0: return (p.as_expr(),a,b)
            l,h=f.refine_root(l,h,eps=(h-l)/8)
    return f.as_expr(),(lo,hi),[(i,delta(i,d-1),delta(i,d)) for i in range(d//2+1,d-1)],delta(d-1,d)
print("Totals:",{n:dict(c) for n,c in counts.items()},"failed layer witnesses:",failures)
for (b,c),ids in sources.items():
    print("array",b,c,"number",len(ids),"source",ids[0],"certificate",certificate(b,c))
```
