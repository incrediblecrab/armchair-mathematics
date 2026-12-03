```python
from itertools import combinations
from collections import Counter
import numpy as np
from sympy import isprime, primitive_root

def mask(a): return sum(1 << i for i in a)
def parity(a): return (-1)**sum(x>y for i,x in enumerate(a) for y in a[i+1:])
def val(c,a): return parity(a)*c[tuple(sorted(a))] if len(a)==len(set(a)) else 0
def dual(c,n):
    r=len(next(iter(c)))
    def d(a):
        b=tuple(i for i in range(n) if i not in a)
        return parity(a+b)*c[b]
    return {a:d(a) for a in combinations(range(n),n-r)}
def cross(a,b):
    return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3))
def meet(a,b,c,d):
    v=cross(cross(a,b),cross(c,d))
    return tuple(x*(1 if v[2]>0 else -1) for x in v)
A,B,C,D,E,F=[(x,y,1) for x,y in [(0,0),(1,0),(3,0),(0,1),(2,1),(7,1)]]
pts=(A,B,C,D,E,F,meet(A,E,B,D),meet(A,F,C,D),meet(B,F,C,E))
c={}
for i,j,k in combinations(range(9),3):
    v=sum(x*y for x,y in zip(cross(pts[i],pts[j]),pts[k]))
    c[i,j,k]=(v>0)-(v<0)
assert c[6,7,8]==0
c[6,7,8]=1
labels=(0,1,2,3,4,5,7,8)
nc={}
for a in combinations(range(11),4):
    u=tuple(labels[i] for i in a if i<8)
    nc[a]=val(c,u) if len(u)==3 else val(c,u+(6,)) if len(u)==2 else 0
dc=dual(nc,11)
ext=dict(dc)
for a in combinations(range(11),6):
    ext[a+(11,)]=next((v for i in range(11) if (v:=val(dc,a+(i,)))),0)
mc=dual(ext,12)

p=10000019
assert isprime(p)
root=int(primitive_root(p))
def nz(d): return {s:e for s,e in d.items() if e}
class Lattice:
    def __init__(self,ranks):
        self.r=ranks
        full=len(ranks)-1
        L=self.L=sorted((s for s in range(full+1) if all(
            ranks[s|1<<i]>ranks[s] for i in range(full.bit_length()) if not s>>i&1)),
            key=lambda s:(s.bit_count(),s))
        self.ix={s:i for i,s in enumerate(L)}
        z=np.array([[int(h&~k==0) for k in L] for h in L],dtype=np.int64)
        mu=np.eye(len(L),dtype=np.int64)
        for i in reversed(range(len(L))):
            mu[i]-=mu[np.flatnonzero(z[i,i+1:])+i+1].sum(axis=0)
        rk=np.array([ranks[k] for k in L])
        sign=1-2*((rk[None,:]-rk[:,None])%2)
        self.t=abs(mu)@z
        self.iv=sign*self.t
        self.b=-sign*((mu@z)*rk[None,:]-(mu*rk[None,:])@z)
    def at(self,f,h,k): return int(getattr(self,f)[self.ix[h],self.ix[k]])

def lin(a,b):
    n=len(a)
    w=np.concatenate([a,b],axis=1)
    d=1
    for i in range(n):
        if not w[i,i]:
            k=i+1+int(np.flatnonzero(w[i+1:,i])[0])
            w[[i,k]]=w[[k,i]]
            d=-d
        u=int(w[i,i])
        d=d*u%p
        w[i,i:]=w[i,i:]*pow(u,-1,p)%p
        w[i+1:,i:]=(w[i+1:,i:]-w[i+1:,i,None]*w[i,i:])%p
    x=w[:,n:].copy()
    for i in reversed(range(n-1)):
        x[i]=(x[i]-w[i,i+1:n]@x[i+1:])%p
    assert np.array_equal(a@x%p,b)
    return d,x

def reverse_charpoly(a):
    # Similarity reduction and the leading-principal Hessenberg recurrence.
    h=a.copy()
    n=len(h)
    for i in range(n-2):
        k=i+1
        if not h[k,i]:
            choices=np.flatnonzero(h[k+1:,i])
            if not len(choices): continue
            j=k+1+int(choices[0])
            h[[k,j]]=h[[j,k]]
            h[:,[k,j]]=h[:,[j,k]]
        v=h[k+1:,i]*pow(int(h[k,i]),-1,p)%p
        h[k+1:]=(h[k+1:]-v[:,None]*h[k])%p
        h[:,k]=(h[:,k]+h[:,k+1:]@v)%p
    polys=[np.array([1],dtype=np.int64)]
    for i in range(n):
        a=polys[-1]
        z=np.zeros(i+2,dtype=np.int64)
        z[1:]=a
        z[:-1]=(z[:-1]-h[i,i]*a)%p
        u=1
        for k in reversed(range(i)):
            u=u*int(h[k+1,k])%p
            if not u: break
            z[:k+1]=(z[:k+1]-(u*int(h[k,i])%p)*polys[k])%p
        polys.append(z)
    return polys[-1][::-1].copy()

def trim(a):
    a=np.trim_zeros(a,"b")
    return a if len(a) else np.array([0],dtype=np.int64)
def mult(a,b): return trim(np.convolve(a,b)%p)
def slice_det(topes,bit,w):
    a,b=([x for x in topes if bool(x&bit)==v] for v in (False,True))
    if len(a)<len(b): a,b=b,a
    a,b=map(lambda x:np.array(x,dtype=np.int64),(a,b))
    A=w[a[:,None]^a[None,:]]
    B=w[b[:,None]^b[None,:]]
    C=w[(a[:,None]^b[None,:])&~bit]
    da,s=lin(A,C)
    db,y=lin(B,C.T@s%p)
    return trim(reverse_charpoly(y)*(da*db%p)%p)

def audit(ch,n,name):
    g=1<<(n-1)
    I=g-1
    E=2*g-1
    r=len(next(iter(ch)))
    bases=[mask(a) for a,v in ch.items() if v]
    M=Lattice([max((s&b).bit_count() for b in bases) for s in range(E+1)])
    N=Lattice([M.r[s|g]-1 for s in range(I+1)])
    coc=set()
    for a in combinations(range(n),r-1):
        v=[val(ch,a+(i,)) for i in range(n)]
        pos=mask(i for i,x in enumerate(v) if x>0)
        neg=mask(i for i,x in enumerate(v) if x<0)
        if pos|neg: coc.update(((pos,neg),(neg,pos)))
    topes=[]
    un=[]
    for t in range(g,2*g):
        support=0
        bounded=True
        for u,v in coc:
            if u&~t or v&t: continue
            support|=u|v
            if not u&g: bounded=False
        if support==E:
            topes.append(t&I)
            if not bounded: un.append(t&I)
    assert len(topes)-len(un)==M.at("b",0,E)
    num,den,inv=Counter(),Counter(),Counter()
    for l in M.L:
        if l in (0,E): continue
        b=M.at("b",0,l)*M.at("b",l,E)
        if l&g: num[E^l]+=b
        else: den[l]+=b
    for k in N.L:
        a=N.at("iv",k,I)
        for h in N.L:
            if h&~k or h==k: continue
            b=M.at("b",0,h|g)
            if not b: continue
            for l in N.L:
                if h==l or h&~l or l&~k: continue
                inv[l^h]+=a*b*N.at("b",h,l)*N.at("t",l,k)
        for l in M.L:
            if not l or l&~k: continue
            t=M.at("t",l,k|g)
            assert t%2==0
            inv[l]-=a*M.at("b",0,l)*(t//2)
    order=nz(inv)
    assert order==nz({s:num[s]-den[s] for s in num.keys()|den.keys()})
    w=np.array([pow(root,s,p) for s in range(I+1)],dtype=np.int64)
    assert len(set((w*w)%p))==I+1
    slices=[]
    for i in range(n-1):
        bit=1<<i
        lhs=slice_det(un,bit,w)
        rhs=slice_det(topes,bit,w)
        dims=(len(lhs)-1,len(rhs)-1)
        for s,e in order.items():
            a=int(w[s&~bit])**2%p
            f=np.array([1,-a] if s&bit else [1-a],dtype=np.int64)%p
            if e>0:
                for _ in range(e): rhs=mult(rhs,f)
            else:
                for _ in range(-e): lhs=mult(lhs,f)
        assert np.array_equal(lhs,rhs),(name,i,dims)
        slices.append(dims)
    print(name, "positive/unbounded",len(topes),len(un),
          "direct polynomial (U,V) slice degrees",slices,flush=True)
    print("Nonzero numerator/denominator collisions (mask, plus, minus, net):",
          [(s,num[s],den[s],num[s]-den[s]) for s in sorted(num) if num[s] and den[s]])
    print("Distinct predicted supports:",len(order),
          "; coordinate factors with directly audited signed order:",
          sum(s.bit_count() for s in order))
print("Field prime and primitive base:",p,root,flush=True)
audit(mc,12,"normal-crossing generic lift; g last")
# The same lattice-recursion test, now with nontrivial finite flats:
# use its central contraction and decone at w. This is not a test of (2).
audit(nc,11,"auxiliary non-normal-crossing decone at w")
```
