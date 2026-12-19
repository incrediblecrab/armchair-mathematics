```python
import itertools as it
import time
from collections import Counter
from functools import lru_cache
import numpy as np

# The only first-anchor branch not exhausted in runs 12–13:
# H is index two, so each partially sampled fiber is in one H-coset.
# The last fiber, of size two, is either pure or has one point on each side.
s0 = (4,4,4,3,2,2,2,2,2)
r0 = (0,1,3,4,2,5,6,7,8)
anchor = (1,3,3,1,1,1,1,1,0)
assert sum(anchor)==12 and all(sum(j*(i//d%3) for i,j in zip(r0,anchor))%3==0 for d in (1,3))
assert all(0<j<s for s,j in zip(s0[:-1],anchor[:-1]))

# Compact coordinates in H: x+4*z means (x,2*z) in C4^2.
add=lambda a,b: ((a+b)&3) + ((a^b)&4)
neg=lambda a: ((-a)&3)+(a&4)
tr=np.zeros((8,256),np.uint8)
plus=np.zeros((256,256),np.uint8)
S=np.zeros((256,9),np.uint8); S[:,0]=1
for i in range(8):
    p=1<<i
    tr[:,p:2*p]=tr[:,:p]|np.array([1<<add(i,j) for j in range(8)],np.uint8)[:,None]
for i in range(8):
    p=1<<i
    S[p:2*p,1:]=S[:p,1:]|tr[i,S[:p,:-1]]
    plus[p:2*p]=plus[:p]|tr[i]
pc=np.array([i.bit_count() for i in range(256)],np.uint8)
stab=np.sum((tr==np.arange(256))*((1<<np.arange(8))[:,None]),axis=0)
Hs=[h for h in range(1,255,2) if stab[h]==h]
classes=[[a for a in range(256) if a.bit_count()==k and tr[:,a].min()==a] for k in range(5)]
negset=np.array([sum(1<<neg(i) for i in range(8) if u>>i&1) for u in range(256)],np.uint8)
allow=np.array([[sum(1<<v for v in range(4) if not (u>>neg(add(b,2*v))&1))
                 for u in range(256)] for b in range(4)],np.uint8)
@lru_cache(None)
def domain(k,j,h):
    q=8//h.bit_count()
    ds=[]
    for a in classes[k]:
        v=int(plus[h,S[a,j]])
        c=v.bit_count()//h.bit_count()-1
        if stab[v]==h and c<=q-2:ds.append((c,a,v))
    return sorted(ds)

def patterns(s,r):
    out=[]
    def visit(i,left,x,y,row):
        if i==len(s):
            if left==x%3==y%3==0:out.append(row)
            return
        for j in range(max(0,left-sum(s[i+1:])),min(s[i],left)+1):
            visit(i+1,left-j,x+j*(r[i]%3),y+j*(r[i]//3),row+(j,))
    visit(0,12,0,0,())
    return np.array(out,dtype=np.int16)

def estimate(s,J):
    scores=np.zeros(len(J),np.int64)
    for h in Hs:
        q=8//h.bit_count()
        v=np.zeros((len(J),q-1),np.int64);v[:,0]=1
        for i,k in enumerate(s):
            cost=np.array([np.bincount([c for c,a,u in domain(k,j,h)],minlength=q-1)
                           for j in range(k+1)])[J[:,i]]
            y=v*cost[:,0,None]
            for j in range(1,q-1):
                y[:,j:]+=v[:,:-j]*cost[:,j,None]
            v=y
        scores+=v.sum(axis=1)
    return scores

def high_solution(target,d):
    basis={};extra=[]
    for t in np.flatnonzero(target!=15):
        t=int(t);f=int(target[t])
        if not f:return None
        if f.bit_count()==3:
            extra.append((t,f));continue
        for c in (1,2,3):
            vals={(v&c).bit_count()%2 for v in range(4) if f>>v&1}
            if len(vals)!=1:continue
            co=(t if c&1 else 0)|(t<<d if c&2 else 0)
            a=2*co+vals.pop()
            while a>1 and a.bit_length() in basis:a^=basis[a.bit_length()]
            if a==1:return None
            if a:basis[a.bit_length()]=a
    def rec(i,x):
        if i==2*d:
            return x if all(f>>(((t&x).bit_count()%2)+2*((t&(x>>d)).bit_count()%2))&1
                            for t,f in extra) else None
        e=basis.get(i+2,0)
        for b in (((e&1)^((x&(e>>1)).bit_count()%2),) if e else (0,1)):
            y=rec(i+1,x|(b<<i))
            if y is not None:return y
        return None
    return rec(0,0)

def verify(s,r,side,shapes,shifts):
    A=[]
    for i,b,a,t,k in zip(r,side,shapes,shifts,s):
        u=int(tr[t,a]);assert u.bit_count()==k
        for p in range(8):
            if u>>p&1:
                A.append(((4*(i%3)+9*(p%4))%12,(4*(i//3)+9*(b+2*(p//4)))%12))
    assert len(set(A))==len(A)==sum(s)
    D=np.zeros((13,12,12),np.int64);D[0,0,0]=1
    for x,y in A:
        for j in range(12,0,-1):D[j]+=np.roll(D[j-1],(x,y),(0,1))
    print("verified placement:",len(A),"distinct points, D12(0) =",int(D[12,0,0]),
          "points =",A if len(A)==25 else "control",flush=True)
    assert D[12,0,0]==0

def test(s,r,sides,control=False):
    m=len(s);d=m-1;nb=1<<d;stats=Counter()
    J=patterns(s,r)
    scores=estimate(s,J)
    perm=np.argsort(scores,kind="stable");J,scores=J[perm],scores[perm]
    weights=4**np.arange(d,dtype=np.int32)
    pos=(J[:,1:]%4)@weights; rev=((-J[:,1:])%4)@weights
    pop=np.array([i.bit_count() for i in range(nb)],np.int16)
    for side in sides:
        stats["side systems"]+=1
        y=J@np.array(side,np.int16);ix=np.flatnonzero(y%2==0)
        if not len(ix):raise AssertionError("no second anchor")
        if scores[ix[0]]==0:
            stats["zero-bound systems"]+=1;continue
        G=J[ix];anc=G[0]
        shifts=(4*((y[ix]//2)%2)).astype(np.int32)
        flip=rev[ix]<pos[ix]
        keys,ind=np.unique(np.minimum(pos[ix],rev[ix]),return_inverse=True)
        odd=sum(((keys>>(2*i))&1)<<i for i in range(d))
        hi=sum(((keys>>(2*i+1))&1)<<i for i in range(d))
        image=np.where(keys==0,1,np.where(odd==0,5,255)).astype(np.uint8)
        shapes=[0]*m
        def leaf():
            stats["shape leaves"]+=1
            u=np.ones(len(G),np.uint8)
            for i,a in enumerate(shapes):u=plus[u,S[a,G[:,i]]]
            if np.any(u==255):return False
            u=tr[shifts,u];u=np.where(flip,negset[u],u)
            f=np.zeros(len(keys),np.uint8);np.bitwise_or.at(f,ind,u)
            if np.any((f&image)==image):return False
            stats["after coefficient merge"]+=1
            for x in range(nb):
                b=(pop[x&odd]+2*(pop[x&hi]%2))%4
                a=allow[b,f]
                if not np.all(a):continue
                target=np.full(nb,15,np.uint8);target[0]=1
                np.bitwise_and.at(target,odd,a)
                if not np.all(target):continue
                stats["joint high-bit systems"]+=1
                w=high_solution(target,d)
                if w is not None:
                    ts=[0]+[((x>>i)&1)+2*((w>>i)&1)+4*((w>>(d+i))&1) for i in range(d)]
                    verify(s,r,side,shapes,ts)
                    return True
            return False
        for h in Hs:
            ds=[domain(k,int(j),h) for k,j in zip(s,anc)]
            if not all(ds):continue
            order=sorted(range(m),key=lambda i:len(ds[i]))
            mins=[0]*(m+1)
            for t in reversed(range(m)):mins[t]=mins[t+1]+ds[order[t]][0][0]
            budget=8//h.bit_count()-2
            if mins[0]>budget:continue
            stats["subgroup branches"]+=1
            def rec(t,left,im):
                if t==m:return leaf()
                i=order[t]
                for c,a,v in ds[i]:
                    if c+mins[t+1]>left:break
                    new=int(plus[im,v])
                    if stab[new]!=h:continue
                    shapes[i]=a
                    if rec(t+1,left-c,new):return True
                return False
            if rec(0,budget,h):return True,stats
    return False,stats

tic=time.monotonic()
found,_=test((4,)*6,tuple(range(6)),[(0,0,0,1,1,1)],control=True)
assert found
for name,s,r,sides in [
    ("last fiber pure",s0,r0,[(0,)+s for s in it.product(range(2),repeat=8)]),
    ("last fiber split",s0[:-1]+(1,1),r0+(r0[-1],),
     [(0,)+s+(0,1) for s in it.product(range(2),repeat=7)])]:
    found,c=test(s,r,sides)
    print(name,"found",found,"counts",dict(c),"seconds",round(time.monotonic()-tic,2),flush=True)
    if found:break

B=[(x,y) for x in range(12) for y in (0,1)]
D=np.zeros((13,12,12),np.int64);D[0,0,0]=1
for x,y in B:
    for j in range(12,0,-1):D[j]+=np.roll(D[j-1],(x,y),(0,1))
print("explicit lower-bound witness C12 x {0,1}: D12(0) =",int(D[12,0,0]),
      "; minimum D12(0) among its 120 one-point extensions =",
      min(int(D[12,0,0]+D[11,-x%12,-y%12]) for x in range(12) for y in range(2,12)))
```
