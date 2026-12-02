```python
from itertools import combinations
from collections import Counter
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
from sympy.combinatorics import Permutation, PermutationGroup
import sympy as s

I=bytes(range(24))
def inv(g): return bytes(sorted(I,key=g.__getitem__))
def group(gs): return PermutationGroup([Permutation(list(g),size=24) for g in gs or [I]])
def reduced(G):
    out=[]; H=group([])
    for p in G.generators:
        if not H.contains(p):
            out.append(bytes(p(i) for i in I)); H=group(out)
    assert H.order()==G.order()
    return out
mg=[bytes.fromhex(t) for t in (
    '0102030405060708090a0b0c0d0e0f101112131415160017',
    '17160b0f1109130d14051002150712030a040e06080c0100',
    '0010030802130d0e0904050a010c1115060f12140b071617')]
M=group(mg); M22=M.stabilizer(23).stabilizer(22)
assert M.order()==244823040 and M22.order()==443520
P=sum(1<<j for j in (0,1,5,6,7,9,11))
C=[0]
for j in range(12): C += [w^(P<<j) for w in C]
C=[w|((w.bit_count()%2)<<23) for w in C]
O=sorted(w for w in C if w.bit_count()==8)
def basis(words):
    bs=[]; span={0}
    for w in words:
        if w not in span:
            bs.append(w); span |= {z^w for z in span}
    return bs
idx=np.arange(24); powers=1<<idx
chars=1-2*((np.array(C)[:,None]>>idx)&1).astype(np.int8)
V=np.zeros((196560,24),dtype=np.int8); pos=0
for i,j in combinations(range(24),2):
    V[pos:pos+4,i]=[4,4,-4,-4]; V[pos:pos+4,j]=[4,-4,4,-4]; pos+=4
signs=1-2*((np.array([j for j in range(256) if j.bit_count()%2==0])[:,None]>>np.arange(8))&1)
for w in O:
    V[pos:pos+128,[i for i in I if w>>i&1]]=2*signs; pos+=128
for j in I:
    V[pos:pos+4096]=chars; V[pos:pos+4096,j]*=-3; pos+=4096
assert pos==len(V)
def keys(v):
    ab=np.abs(v)
    return (((((ab&1)==0)&(ab!=0))|(ab==3))@powers)<<24 | ((v<0)@powers)
vk=keys(V); order=np.argsort(vk); sk=vk[order]
assert np.all(sk[1:]>sk[:-1])
def lookup(v):
    w=keys(v); loc=np.searchsorted(sk,w)
    assert np.all(loc<len(sk)) and np.array_equal(sk[loc],w)
    p=order[loc].astype(np.int32)
    assert np.array_equal(V[p],v)
    return p
def point(g,sgn=1):return lookup(sgn*V[:,list(inv(g))])
def sign(w):return lookup(V*(1-2*((w>>idx)&1).astype(np.int8)))
def vid(v):return int(lookup(v[None,:])[0])
T=(3<<22)|3
sext=[T]+[T^w for w in O if (T&w)==T]
J=np.array([[i for i in I if t>>i&1] for t in sext])
def had():
    v=V[:,J]; sums=v.sum(axis=2,dtype=np.int16)
    assert not np.any(sums%2)
    v=(sums[:,:,None]//2-v).astype(np.int8); v[:,0,:]*=-1
    w=np.empty_like(V); w[:,J]=v
    return lookup(w)
a,c=mg[:2]
def tbl(g):return bytes.maketrans(I,g)
sw=a.translate(tbl(c)).translate(tbl(inv(a)))
S=3<<22
Ag=[point(g) for g in reduced(M22)]+[sign(w) for w in basis(w for w in C if not w&S)]
gp=Ag+[point(sw,-1),had()]
gi=[np.argsort(p).astype(np.int32) for p in gp]
x=np.zeros(24,np.int8); x[22:]=[4,-4]
z0=np.zeros_like(x); z0[22:]=4
zid=vid(z0); xid=vid(x); ix=np.arange(len(V),dtype=np.int32)
assert all(p[xid]==xid for p in gp) and all(p[zid]==zid for p in Ag)
dot=V@x.astype(np.int16)
Z=np.flatnonzero(dot==0); assert len(Z)==93150

def tree(base,gs):
    par=np.full(len(gs[0]),-1,np.int32); by=np.full(len(par),-1,np.int16)
    par[base]=base; front=np.array([base],np.int32)
    while len(front):
        ns=[]
        for j,g in enumerate(gs):
            y=g[front]; keep=par[y]<0; yy=y[keep]
            par[yy]=front[keep]; by[yy]=j; ns.append(yy)
        front=np.concatenate(ns)
    return par,by
def path(t,base,par,by):
    out=[]
    while t!=base:
        out.append(by[t]);t=par[t]
    return out[::-1]
assert np.count_nonzero(tree(zid,gp)[0]>=0)==len(Z)
def restrict(gs,Y):
    labels=np.full(len(V),-1,np.int32); labels[Y]=np.arange(len(Y))
    out=[labels[p[Y]] for p in gs]
    assert all(np.all(q>=0) for q in out)
    return out
def orbits(gs):
    n=len(gs[0]); cols=np.concatenate(gs)
    return connected_components(coo_matrix((np.ones(len(cols),np.int8),
        (np.tile(np.arange(n,dtype=np.int32),len(gs)),cols)),shape=(n,n)).tocsr(),directed=False)

def certificate(B,C):
    d=len(B); k=B[0]; b=B+[0]; c=[0]+C; x=s.Symbol('x')
    a=[k-c[i]-b[i] for i in range(d+1)]
    def Q(e):return s.Poly(e,x,domain=s.QQ)
    f,g=Q(1),Q(x-a[0])
    for j in range(1,d+1):f,g=g,Q(x-a[j])*g-b[j-1]*c[j]*f
    rt=sorted((l,r,h) for h,e in g.factor_list()[1] for (l,r),m in h.intervals(eps=s.Rational(1,10**9)))
    assert len(rt)==d+1 and rt[-1][:2]==(k,k) and all(rt[j][1]<rt[j+1][0] for j in range(d))
    l,r,h=rt[-2]; u=[Q(1),Q(x/k)]
    for j in range(1,d):u.append(((Q(x-a[j])*u[j]-c[j]*u[j-1]).mul_ground(s.Rational(1,b[j]))).rem(h))
    def signq(q):
        q=q.rem(h)
        if q.is_zero:return 0
        L,R=l,r
        while True:
            lo=hi=0
            for v in q.all_coeffs():
                pr=(lo*L,lo*R,hi*L,hi*R)
                lo,hi=min(pr)+v,max(pr)+v
            if lo>0:return 1
            if hi<0:return -1
            L,R=h.refine_root(L,R,eps=(R-L)/4)
    def D(i,j):return (i*i*(1-u[j])-j*j*(1-u[i])).rem(h)
    return str(h.as_expr()),str((l,r)),[(i,str(D(i,d-1).as_expr()),signq(D(i,d-1)),
              str(D(i,d).as_expr()),signq(D(i,d))) for i in range(d//2+1,d-1)]

def screen(name,Y,base,gs,hs):
    n=len(Y); base=int(np.searchsorted(Y,base)); gs=restrict(gs,Y); hs=restrict(hs,Y)
    assert all(h[base]==base for h in hs)
    par,by=tree(base,gs);assert np.all(par>=0)
    r,lab=orbits(hs)
    reps=np.full(r,n,dtype=np.int32); np.minimum.at(reps,lab,np.arange(n))
    ords=[lab[base]]+[j for j in range(r) if j!=lab[base]]
    reps=reps[ords]; reps[0]=base; lab=np.argsort(ords)[lab]
    sizes=np.bincount(lab)
    print(name,"degree",n,"rank",r,"subdegrees",sizes.tolist(),flush=True)
    if r<6:return
    ginv=[np.argsort(p).astype(np.int32) for p in gs]
    T=np.zeros((r,r,r),dtype=np.int64); star=[]
    for j,t in enumerate(reps):
        v=lab
        for g in path(t,base,par,by):v=v[ginv[g]]
        star.append(int(v[base]))
        T[:,j,:]=np.bincount(v*r+lab,minlength=r*r).reshape(r,r)
    assert all(star[star[i]]==i for i in range(r)) and np.all(T.sum(axis=2)==sizes[:,None])
    if not all(np.array_equal(T[i]@T[j],T[j]@T[i]) for i,j in combinations(range(r),2)):
        print("  noncommutative",flush=True);return
    blocks=[tuple(sorted({i,star[i]})) for i in range(1,r) if i<=star[i]]
    mats=[T[list(bb)].sum(axis=0) for bb in blocks]
    counts=Counter(); found=[]; rejects=[]
    def visit(A,start,chosen):
        dist=[-1]*r;dist[0]=0;q=[0]
        for j in q:
            for t in np.flatnonzero(A[j]):
                if dist[t]<0:dist[t]=dist[j]+1;q.append(int(t))
        d=max(dist)
        if len(q)==r and d<=4:
            counts["d<=4"]+=1<<(len(blocks)-start);return
        if len(q)<r:counts["disconnected"]+=1
        else:
            counts["d="+str(d)]+=1
            B=[];C=[]
            for j in range(d+1):
                lay=np.flatnonzero(np.array(dist)==j)
                vals=A[lay]@np.array([[int(v==t) for t in (j-1,j,j+1)] for v in dist],np.int64)
                if np.any(vals!=vals[0]):
                    if len(rejects)<6:rejects.append((chosen,j,np.unique(vals,axis=0).tolist()))
                    break
                if j:C.append(int(vals[0,0]))
                if j<d:B.append(int(vals[0,2]))
            else:found.append(([V[Y[reps[i]]].tolist() for h in chosen for i in blocks[h]],B,C,certificate(B,C)))
        for j in range(start,len(blocks)):visit(A+mats[j],j+1,chosen+(j,))
    visit(np.zeros((r,r),np.int64),0,())
    assert sum(counts.values())==1<<len(blocks)
    print("  EXHAUSTED; blocks",blocks,"counts including empty",dict(counts),
          "DR survivors",found,"first rejection witnesses",rejects,flush=True)

rng=np.random.default_rng(62534)
sizeA=(1<<10)*443520
for inner in (8,16):
    if inner==8:
        w=next(w for w in O if w>>22==1)
        y=np.array([2*(w>>i&1) for i in I],dtype=np.int8)
        stab=M22.subgroup_search(lambda p:all((w>>p(i)&1)==(w>>i&1) for i in I))
        name="Co2/McL"
    else:
        y=np.zeros_like(x); y[[21,22]]=4; w=(1<<21)|(1<<22)
        stab=M22.stabilizer(21)
        name="Co2/U6(2)"
    Y=np.flatnonzero(dot==inner); base=vid(y); par,by=tree(base,gp)
    assert np.array_equal(np.flatnonzero(par>=0),Y)
    bs=basis(t for t in C if not t&(w|S))
    H=[point(g) for g in reduced(stab)]+[sign(t) for t in bs]
    # A fixes x and z0, hence fixes 8e22=x+z0 and its coordinate frame.
    # A_y is exactly the monomial subgroup just constructed.
    sizeAy=(1<<len(bs))*stab.order()
    sizeG=sizeA*len(Z); needed,rem=divmod(sizeG,len(Y)*sizeAy)
    assert rem==0 and all(p[base]==base and p[zid]==zid for p in H)
    iz=int(np.searchsorted(Z,zid))
    for j in range(100):
        if j==0 or j%3==0:
            length=np.count_nonzero(tree(iz,restrict(H,Z))[0]>=0)
            print(name,"stabilizer certificate |A_y|",sizeAy,"orbit of z0",length,"target",needed,flush=True)
            if length==needed:break
            assert length<needed
        t=int(rng.choice(Y)); k=int(rng.integers(len(gp))); v=gp[k][t]
        h=ix
        for m in path(t,base,par,by): h=gp[m][h]
        h=gp[k][h]
        for m in reversed(path(v,base,par,by)):h=gi[m][h]
        assert h[base]==base
        H.append(h)
    else: raise RuntimeError("stabilizer not certified")
    assert len(Y)*sizeAy*length==sizeG
    screen(name,Y,base,gp,H)
```
