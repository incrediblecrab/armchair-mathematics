```python
from collections import Counter
from itertools import combinations
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
import sympy as s
from sympy.combinatorics import Permutation, PermutationGroup

I=bytes(range(24))
def tab(g): return bytes.maketrans(I,g)
def inv(g): return bytes(sorted(I,key=g.__getitem__))
def P(g): return Permutation(list(g),size=24)
def group(gs): return PermutationGroup([P(g) for g in gs or [I]])
def reduced(gs):
    out=[]; H=group([])
    for g in gs:
        if not H.contains(P(g)):
            out.append(g); H=group(out)
    return out
p=sum(1<<j for j in (0,1,5,6,7,9,11))
C=[0]
for j in range(12): C += [w^(p<<j) for w in C]
C=[w|((w.bit_count()%2)<<23) for w in C]
O=sorted(w for w in C if w.bit_count()==8)
oset=set(O)
def preserves(g):
    return all(sum(1<<g[i] for i in I if w>>i&1) in oset for w in O)
a=bytes([(i+1)%23 for i in range(23)]+[23])
c=bytes([23]+[(-pow(i,-1,23))%23 for i in range(1,23)]+[0])
b=list(I)
for cyc in ((3,17,10,7,9),(4,13,14,19,5),(8,18,11,12,23),(15,20,22,21,16)):
    for i,j in zip(cyc,cyc[1:]+cyc[:1]): b[i-1]=j-1
b=bytes(b); neg=bytes([(-i)%23 for i in range(23)]+[23])
mg=[a,c]+[g for g in (b,neg.translate(tab(b)).translate(tab(neg))) if preserves(g)]
M=group(mg)
if M.order()!=244823040:
    mem=[[j for j,w in enumerate(O) if w>>i&1] for i in I]
    pat=[0]*759; profiles=[]
    for i in I:
        profiles.append(sorted(pat[j] for j in mem[i]))
        for j in mem[i]: pat[j]|=1<<i
    def lifts(xs,used,pat):
        i=len(xs)
        if i==24:
            yield bytes(xs)
            return
        for q in ([i] if i<5 else I):
            if used>>q&1 or sorted(pat[j] for j in mem[q])!=profiles[i]: continue
            pp=pat.copy()
            for j in mem[q]: pp[j]|=1<<i
            yield from lifts(xs+[q],used|1<<q,pp)
    for g in lifts([],0,[0]*759):
        if not M.contains(P(g)):
            mg.append(g); M=group(mg)
            if M.order()==244823040: break
assert M.order()==244823040
M22=M.stabilizer(23).stabilizer(22)
m22=reduced([bytes(g(i) for i in I) for g in M22.generators])
assert group(m22).order()==443520
print("M24 generators (hex images 0-based):",[g.hex() for g in mg],flush=True)

powers=(1<<np.arange(24,dtype=np.int64))
chars=1-2*((np.array(C)[:,None]>>np.arange(24))&1).astype(np.int8)
V=np.zeros((196560,24),dtype=np.int8); pos=0
for i,j in combinations(range(24),2):
    V[pos:pos+4,i]=[4,4,-4,-4]; V[pos:pos+4,j]=[4,-4,4,-4]; pos+=4
signs=1-2*((np.array([j for j in range(256) if j.bit_count()%2==0])[:,None]>>np.arange(8))&1)
for w in O:
    inds=[i for i in I if w>>i&1]
    V[pos:pos+128,inds]=2*signs; pos+=128
for j in I:
    V[pos:pos+4096]=chars; V[pos:pos+4096,j]*=-3; pos+=4096
assert pos==len(V)
def keys(V):
    ab=np.abs(V)
    # Exceptional coordinate for the odd type; support for the two even types.
    sup=(((ab&1)==0)&(ab!=0)) | (ab==3)
    return (sup@powers)<<24 | ((V<0)@powers)
def indexer(V):
    k=keys(V); order=np.argsort(k); sk=k[order]
    assert np.all(sk[1:]>sk[:-1])
    def lookup(W):
        w=keys(W); loc=np.searchsorted(sk,w)
        assert np.all(loc<len(sk)) and np.array_equal(sk[loc],w)
        dest=order[loc].astype(np.int32)
        assert np.array_equal(V[dest],W)
        return dest
    return lookup

def basis(ws):
    span={0}; bs=[]
    for w in ws:
        if w not in span:
            bs.append(w); span |= {z^w for z in span}
    return bs
def signmap(w):
    signs=1-2*((w>>np.arange(24))&1).astype(np.int8)
    return lambda v:v*signs
def pointmap(g,sgn=1):
    perm=np.array(list(inv(g)))
    return lambda v:sgn*v[:,perm]
T=(3<<22)|3
sext=[T]+[T^w for w in O if (T&w)==T]
J=np.array([[i for i in I if t>>i&1] for t in sext])
assert J.shape==(6,4) and len(set(J.ravel()))==24
def had(v):
    w=v[:,J]; sums=w.sum(axis=2,dtype=np.int16)
    assert np.all(sums%2==0)
    w=(sums[:,:,None]//2-w).astype(np.int8)
    w[:,0,:]*=-1
    ans=np.empty_like(v); ans[:,J]=w
    return ans
sw=a.translate(tab(c)).translate(tab(inv(a)))
assert (sw[22],sw[23])==(23,22)
K=[pointmap(g) for g in m22]+[signmap(w) for w in basis([w for w in C if w>>22==0])]
swap=pointmap(sw,-1)
G2=K+[swap,had]
G0=[pointmap(g) for g in mg]+[signmap(w) for w in basis(C)]+[had]
x=np.zeros(24,dtype=np.int8); x[22:]=[4,-4]
y=np.zeros(24,dtype=np.int8); y[22:]=[4,4]
assert all(np.array_equal(f(x[None,:])[0],x) for f in G2)
assert all(np.array_equal(f(y[None,:])[0],y) for f in K)
assert np.array_equal(swap(y[None,:])[0],-y)
assert np.array_equal(had(had(V[:1104])),V[:1104])
look=indexer(V)
hp=look(had(V))
assert np.array_equal(hp[hp],np.arange(len(V)))
print("Leech sextet involution certified on all 196560 minimal vectors",flush=True)

def score(B,C):
    d=len(B); k=B[0]; b=B+[0]; c=[0]+C; x=s.Symbol('x')
    a=[k-c[i]-b[i] for i in range(d+1)]
    def Q(e): return s.Poly(e,x,domain=s.QQ)
    f,g=Q(1),Q(x-a[0])
    for j in range(1,d+1): f,g=g,Q(x-a[j])*g-b[j-1]*c[j]*f
    rt=sorted((l,r,h) for h,e in g.factor_list()[1] for (l,r),m in h.intervals(eps=s.Rational(1,10**9)))
    assert len(rt)==d+1 and rt[-1][:2]==(k,k) and all(rt[j][1]<rt[j+1][0] for j in range(d))
    l,r,h=rt[-2]; u=[Q(1),Q(x/k)]
    for j in range(1,d):
        u.append(((Q(x-a[j])*u[j]-c[j]*u[j-1]).mul_ground(s.Rational(1,b[j]))).rem(h))
    def sign(q):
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
    def D(i,j):return i*i*(1-u[j])-j*j*(1-u[i])
    return (str(h.as_expr()),str((l,r)),[(i,sign(D(i,d-1)),sign(D(i,d))) for i in range(d//2+1,d-1)])

def screen(name,states,root,G,H,lines=False):
    lookup=indexer(states)
    if lines:
        minus=lookup(-states); choose=np.flatnonzero(np.arange(len(states))<minus)
        labels=np.full(len(states),-1,dtype=np.int32)
        labels[choose]=labels[minus[choose]]=np.arange(len(choose))
        vv=states[choose]
        def make(fn): return labels[lookup(fn(vv))]
        base=int(labels[lookup(root[None,:])[0]])
    else:
        vv=states
        def make(fn): return lookup(fn(vv))
        base=int(lookup(root[None,:])[0])
    n=len(vv)
    cache={}
    def perm(fn):
        if fn not in cache:cache[fn]=make(fn)
        return cache[fn]
    gp=[perm(fn) for fn in G]; hq=[perm(fn) for fn in H]
    ix=np.arange(n,dtype=np.int32)
    assert all(p[base]==base for p in hq)
    cols=np.concatenate(hq)
    A=coo_matrix((np.ones(len(cols),dtype=np.int8),(np.tile(ix,len(hq)),cols)),shape=(n,n)).tocsr()
    r,lab=connected_components(A,directed=False)
    reps=np.full(r,n,dtype=np.int32); np.minimum.at(reps,lab,ix)
    l0=lab[base]; order=[l0]+[j for j in range(r) if j!=l0]
    reps=reps[order]; reps[0]=base; lab=np.argsort(order)[lab]
    sizes=np.bincount(lab)
    print(name,"degree",n,"stabilizer orbits",r,"subdegrees",list(map(int,sizes)),flush=True)
    par=np.full(n,-1,np.int32); by=np.full(n,-1,np.int16); par[base]=base
    front=np.array([base],dtype=np.int32)
    while len(front):
        new=[]
        for j,p in enumerate(gp):
            z=p[front]; ok=par[z]<0; t=z[ok]; par[t]=front[ok]; by[t]=j; new.append(t)
        front=np.concatenate(new)
    assert np.all(par>=0)
    if r<6:return
    ginv=[np.argsort(p).astype(np.int32) for p in gp]
    T=np.zeros((r,r,r),dtype=np.int64); star=[]
    for j,t in enumerate(reps):
        path=[]
        while t!=base:
            path.append(by[t]);t=par[t]
        v=lab
        for g in reversed(path):v=v[ginv[g]]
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
            else:found.append((chosen,B,C,score(B,C)))
        for j in range(start,len(blocks)):visit(A+mats[j],j+1,chosen+(j,))
    visit(np.zeros((r,r),dtype=np.int64),0,())
    assert sum(counts.values())==1<<len(blocks)
    print("  EXHAUSTED; blocks",blocks,"counts including empty",dict(counts),
          "DR survivors",found,"first rejection witnesses",rejects,flush=True)

Z=V[(V@x.astype(np.int16))==0]
assert len(Z)==93150
# Fixing x and y fixes x+y=8e22, hence its norm-eight frame,
# so the full pair stabilizer is monomial: shortened Golay signs times M22.
screen("Co2 / (2^10:M22), oriented orthogonal minimal vectors",Z,y,G2,K)
screen("Co2 / (2^10:M22:2), orthogonal minimal lines",Z,y,G2,K+[swap],True)
screen("Co0 / Co2, oriented minimal vectors",V,x,G0,G2)
```
