```python
import itertools as it, hashlib, time
from collections import Counter
import numpy as np

start=time.monotonic()
E=(1,2,3); O=(0,0,0)
def act(g,p): return tuple(p[i-1] if i>0 else -p[-1-i] for i in g)
def inv(g): return tuple(g.index(i)+1 if i in g else -1-g.index(-i) for i in E)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def pos(r): return next(i for i in r if i)>0
signs=list(it.product((-1,1),repeat=3))
G=sorted(tuple(a*b for a,b in zip(p,s)) for p in it.permutations(E) for s in signs)
gi={g:i for i,g in enumerate(G)}
R=[r for r in it.product((-1,0,1),repeat=3) if r!=O]; ri={r:i for i,r in enumerate(R)}
A=[r for r in R if pos(r) and dot(r,r)<=2]
S=[((1,1,0),(-2,-1,3)),(O,(2,1,3)),(O,(1,3,2)),(O,(1,2,-3))]
def mirror(a):
    b=tuple(2*i//dot(a,a) for i in a)
    return b,tuple(next((j+1)*v for j in range(3) if (v:=int(i==j)-b[i]*a[j])) for i in range(3))
mir=[mirror(a) for a in A]
neg=np.array([[int(not pos(act(inv(g),a))) for a in A] for g in G],np.int16)
def length(p,g): return sum(abs(dot(a,p)-int(e)) for a,e in zip(A,neg[gi[g]]))
def word(p,g):
    out=[]
    while (l:=length(p,g)):
        for s,(b,f) in enumerate(S):
            z=tuple(x+y for x,y in zip(b,act(f,p))); h=act(f,g)
            if length(z,h)==l-1:
                out.append(s); p,g=z,h; break
        else: raise AssertionError
    return out
trans=np.array([[ri[act(g,r)] for r in R] for g in G])
sg=np.array([[gi[act(f,g)] for g in G] for _,f in S])
sc=np.array([[dot(b,r) for r in R] for b,_ in S])
def support(wd):
    h=np.full((48,26),-10000); h[gi[E]]=0
    for s in reversed(wd):
        t=h[sg[s][:,None],trans[gi[S[s][1]]][None,:]]
        h=np.maximum(h,np.where(t==-10000,t,t+sc[s]))
    assert h.min()>-10000
    return h-6
old={E,*[f for _,f in S[1:]]}
V=[tuple(d*(i==j) for j in range(3)) for i in range(3) for d in (-2,2)]
def ic(v,h): return act(inv(h),tuple(-i for i in v)),inv(h)
reps=[(v,h) for v in V for h in G if h not in old and (v,h)<=ic(v,h)]
words=[word(tuple(3*i for i in v),g) for v,g in reps]
L=np.array([len(w)-30 for w in words],np.int16)
H=np.stack([support(w) for w in words]).astype(np.int8)
rows,ix=np.unique(H.reshape(-1,26),axis=0,return_inverse=True)
ix=ix.reshape(len(reps),48)
fg=np.array([[gi[act(f,g)] for g in G] for _,f in mir])

# Use the verified cap-2 outside/zero/positive classification on shells 0,1,2.
P2=list(it.product(range(-2,3),repeat=3)); p2i={p:i for i,p in enumerate(P2)}
def id2(p): return p2i[tuple(max(-2,min(i,2)) for i in p)]
rr=np.array(R,np.int16); pp=np.array(P2,np.int16)
N2=2*np.arange(3)[:,None]+abs(pp).sum(axis=1)[None,:]
sl=(N2[:,:,None]-(pp@rr.T)[None,:,:])[:,:,None,:]+rows[None,None,:,:]
mem=(sl>=0).all(-1)[:,:,ix]
degree=np.zeros(mem.shape,np.int16)
for i,(b,f) in enumerate(mir):
    m=rr@np.array(b)
    hi=(sl[:,:,:,m>0]//m[m>0]).min(-1)
    lo=(sl[:,:,:,m<0]//(-m[m<0])).min(-1)
    ct=np.where((sl[:,:,:,m==0]>=0).all(-1),np.maximum(0,1+hi+lo),0)
    degree+=ct[:,:,ix[:,fg[i]]].astype(np.int16)
q=degree-(5*N2[:,:,None,None]+L[None,None,:,None])
def pack(z): return np.ascontiguousarray(np.packbits(z.swapaxes(2,3),axis=-1,bitorder="little"))
Q0=pack(mem&(q==0)); QP=pack(mem&(q>0))

# A zero's detector status depends only on d, signs, magnitudes clipped
# at 3, and the weak order of the magnitudes. Encode an exact canonical
# representative of these data, not a representative of the group element.
def Dkey(p):
    big=sorted({abs(i) for i in p if abs(i)>=3})
    return tuple(i if abs(i)<3 else (1 if i>0 else -1)*(3+big.index(abs(i))) for i in p)
types=sorted({Dkey(p) for p in it.product(range(-5,6),repeat=3)})
ti={p:i for i,p in enumerate(types)}
# In direction a, translation changes p -> p+j*b, mirror index k=M+j.
# The two cutoffs are equivalent to x and the identity alcove being on
# the same side of this mirror, for each possible finite orientation e.
def upmask(M,j):
    k=M+j
    return sum(1<<e for e in (0,1) if (k>=1 and j>=1-e) or (k<=0 and j<=-e))
def l1(p): return sum(map(abs,p))
def shift(p,b,j): return tuple(a+j*c for a,c in zip(p,b))
allow=np.array([[(mask>>neg[:,i])&1 for mask in range(4)] for i in range(9)],np.uint8)
pm=[[(QP[:,:,fg[i],:] * allow[i,mask][None,None,:,None]) for mask in range(4)] for i in range(9)]

# To see why Dkey suffices, look on either upward ray beyond j=0,-M.
# After a signed permutation the ray starts from p or s_a(p).
# For a short root it increases one magnitude by 2t, 1<=t<=d.
# For a long root it increases both aligned coordinates by t. Write
# their starting values as l<=h with l+h>=0. If l>=0 then t<=d.
# If l<0, shell d is unchanged for 1<=t<=-l. Throughout this part
# h+t>=2, and the other coordinate takes precisely the capped values
# attained on [l+1,0]. For t=-l+s, 1<=s<=d, the shell is d-s.
# Endpoints j=0,-M need only the sign of M and the orientation bit.
D=np.zeros((3,len(types),48,Q0.shape[-1]),np.uint8)
d_arcs=0
for itype,p in enumerate(types):
    w0=l1(p)
    for d in range(3):
        N=w0+2*d
        acc=D[d,itype]
        for i,(a,(b,f)) in enumerate(zip(A,mir)):
            M=dot(a,p)
            targets={}
            for j in range(-N-max(map(abs,p)),N+max(map(abs,p))+1):
                mask=upmask(M,j)
                if not mask: continue
                z=shift(p,b,j); delta=N-l1(z)
                if delta<0: continue
                assert delta%2==0 and delta//2<=d
                dst=(delta//2,id2(z))
                targets[dst]=targets.get(dst,0)|mask
            for (dz,iz),mask in targets.items():
                acc|=pm[i][mask][dz,iz]
            d_arcs+=len(targets)
        acc &= Q0[d,id2(p)]
U=Q0[:,[id2(p) for p in types]] & ~D

# Cover candidates have k in {0,1,M-e,M+1-e}; their translations
# are p or s_a(p) shifted by at most one coroot. Compress the sorted
# absolute-coordinate gaps at 5, keeping parity (large odd -> 5,
# large even -> 6). This retains every comparison after shifts of
# magnitude <=2: any gap >=5 remains strictly positive even after
# two opposite shifts. It also retains signed magnitudes clipped at 3
# after these shifts, and the change of l1 (hence the target shell).
def gaps(p):
    a,b,c=sorted(map(abs,p))
    return a,b-a,c-b
base=[p for p in it.product(range(-18,19),repeat=3) if sum(p)%2==0 and max(gaps(p))<=6]
pop=np.array([i.bit_count() for i in range(256)],np.uint8)
mult=np.zeros((3,len(types)),np.int64)
pd=[[(D[:,:,fg[i],:] * allow[i,mask][None,None,:,None]) for mask in range(4)] for i in range(9)]
narcs=0; hits=0; witnesses=[]; params=Counter()
for p in base:
    itype=ti[Dkey(p)]; w0=l1(p)
    for d in range(3):
        N=w0+2*d
        if N<6: continue
        mult[d,itype]+=1; params[N//2]+=1
        und=U[d,itype]
        if not und.any(): continue
        for i,(a,(b,f)) in enumerate(zip(A,mir)):
            M=dot(a,p)
            for k in {0,1,M-1,M,M+1}:
                j=k-M
                kmask=sum(1<<e for e in (0,1) if k in (0,1,M-e,M+1-e))
                mask=kmask & upmask(M,j)
                if not mask: continue
                z=shift(p,b,j); delta=N-l1(z)
                if delta<0: continue
                assert delta%2==0 and delta//2<=d
                iz=ti[Dkey(z)]; dz=delta//2
                bad=und & pd[i][mask][dz,iz]
                narcs+=1
                if bad.any():
                    hits+=int(pop[bad].sum())
                    if len(witnesses)<4:
                        g,iw=np.argwhere(np.unpackbits(bad,axis=-1,bitorder="little"))[0]
                        witnesses.append((reps[iw],N//2,(p,G[g]),(a,k),(z,G[fg[i,g]])))
def tally(z):
    cnt=np.unpackbits(z,axis=-1,bitorder="little").sum(axis=2,dtype=np.int64)
    return (cnt*mult[:,:,None]).sum(axis=(0,1))[:len(reps)]
dc=tally(D); uc=tally(U)
digest=hashlib.sha256()
for a in (H,L.astype("<i2"),Q0,QP,D,U,mult.astype("<i8")): digest.update(a.tobytes())
print("families / inverse reps / detector types:",264,len(reps),len(types))
print("canonical translations / physical (translation,shell) classes:",len(base),int(mult.sum()))
print("parameters of physical class representatives:",min(params),max(params))
print("detector transition entries / tested cover-candidate entries:",d_arcs,narcs)
print("zero bases, directly detected / undetected (over inverse reps):",int(dc.sum()),int(uc.sum()))
print("inverse reps with at least one directly detected zero:",np.count_nonzero(dc))
print("undetected-to-detected candidate edges:",hits,"witnesses:",witnesses)
print("table digest:",digest.hexdigest(),"seconds:",round(time.monotonic()-start,2))
```
