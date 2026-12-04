```python
from itertools import permutations, product
from functools import lru_cache
from collections import Counter
from math import factorial
from fractions import Fraction
import numpy as np

def parts(n,k=16):
    if not n:
        yield (); return
    for i in range(min(n,k),0,-1):
        for p in parts(n-i,i): yield (i,)+p
@lru_cache(None)
def chi(lam,t):
    if not t:return int(not lam)
    r=len(lam); bs=[x+r-i-1 for i,x in enumerate(lam)]; s=0
    for b in bs:
        c=b-t[0]
        if c<0 or c in bs:continue
        ds=sorted([d for d in bs if d!=b]+[c],reverse=True)
        nu=tuple(x for i,d in enumerate(ds) if (x:=d-r+i+1)>0)
        s+=(-1)**sum(c<d<b for d in bs)*chi(nu,t[1:])
    return s
def mul(x,y):
    r=0
    while y:
        if y&1:r^=x
        x=(x<<1)^(11 if x&4 else 0);y>>=1
    return r
def pw(x,n):
    r=1
    for _ in range(n):r=mul(r,x)
    return r
I=tuple(range(8)); S=list(permutations(I))
def ty(p):
    z=set(); t=[]
    for i in I:
        if i not in z:
            k=0
            while i not in z:z.add(i);i=p[i];k+=1
            t.append(k)
    return tuple(sorted(t,reverse=True))
idx={p:i for i,p in enumerate(S)}
tt=[ty(p) for p in S]; tc=Counter(tt); U=list(parts(8))
T=[tc[t] for t in U]
A={tuple(mul(a,x)^b for x in I) for a in range(1,8) for b in I}
D={tuple(mul(a,pw(x,e))^b for x in I) for a in range(1,8) for b in I for e in (1,2,4)}
B={tuple((a if x&1 else 0)^(b if x&2 else 0)^(c if x&4 else 0)^v for x in I)
   for a,b,c in permutations(range(1,8),3) if c!=a^b for v in I}
def comp(p,q):return tuple(q[i] for i in p)
def gens(G):
    done={I};g=[]
    for p in sorted(G):
        if p in done:continue
        g.append(p);todo=list(done)
        while todo:
            x=todo.pop()
            for a in g:
                y=comp(x,a)
                if y not in done:done.add(y);todo.append(y)
    return g
def prof(G):return Counter(ty(p) for p in G)
def fixed(G,a):return sum(n*chi(a,t) for t,n in prof(G).items())//len(G)
Z=[p for p in parts(16) if not sum(x*(x-1)//2-i*x for i,x in enumerate(p))]
# Restriction of all allowed S16 constituents to S8 x S8; include sign as
# well as trivial because the indicator is supported only on even centers.
X=np.array([[chi(a,t)*tc[t] for t in U] for a in U],dtype=np.int64)
allow=np.zeros((22,22),dtype=bool)
for p in Z+[(16,),(1,)*16]:
    V=np.array([[chi(p,tuple(sorted(t+w,reverse=True))) for w in U] for t in U],dtype=np.int64)
    M=X@V@X.T
    assert np.all(M%factorial(8)**2==0) and M.min()>=0
    allow|=M!=0
print("allowed restricted character pairs",allow.sum(),"of",22**2,flush=True)

# For each independent layer average, an integer is the number of fine
# (D x 1, diagonal A) packets in that projected double orbit of S8 x S8.
# Work with numbers of elements, scaled down by the actual subgroup of the
# free packet action preserving each projection. Both groups act on the right.
def component(name,P,Q):
    pg,qg=gens(P),gens(Q)
    todo=set(range(40320)); reps=[]; counts=[]; lab=np.zeros(40320,dtype=np.int32)
    while todo:
        r=min(todo); todo.remove(r); seen=[r]
        for j in seen:
            s=S[j]
            for z in [comp(p,s) for p in pg]+[comp(s,q) for q in qg]:
                h=idx[z]
                if h in todo:todo.remove(h);seen.append(h)
        lab[seen]=len(reps);reps.append(r);counts.append(len(seen))
    signs=np.array([len(tt[r])%2 for r in reps])
    mixed=any(len(ty(p))%2 for p in P|Q)
    active=[i for i,a in enumerate(U) if fixed(P,a) and fixed(Q,a)]
    # Integer class-sum matrices at representatives. Their rows act on cell
    # densities. Scale the columns by 8! / orbit size to act on cell counts.
    qlist=np.array(S,dtype=np.int8)
    lkup={bytes(p):j for j,p in enumerate(qlist)}
    tab=np.array([[chi(U[i],t) for t in U] for i in active],dtype=np.int32)
    typ=np.array([U.index(t) for t in tt]);n=len(reps)
    cls=np.zeros((len(active),n,n),dtype=np.int64)
    for j,r in enumerate(reps):
        dest=lab[[lkup[bytes(p)] for p in qlist[:,S[r]]]]
        cnt=np.bincount(typ*n+dest,minlength=22*n).reshape(22,n)
        cls[:,j,:]=tab@cnt
    # Detailed balance: transposing the density operators gives operators on mass.
    cls=cls.transpose(0,2,1)
    print(name,"cells",n,"active",[(U[i],) for i in active],flush=True)
    return (reps,np.array(counts),signs,mixed,dict(zip(active,cls)))

# Eliminate streamed necessary equations over Z/2^k or Z/3^k without
# overflowing int64. Unit-pivot recursion, with no division by a nonunit.
def check(A,y,p,e):
    mod=p**e; V=np.column_stack((A,y)).astype(np.int64)%mod
    r=0; stages=[]
    for k in range(e):
        start=r
        for c in range(r,A.shape[1]):
            nz=np.flatnonzero(V[r:,c]%p)
            if not len(nz):continue
            i=r+int(nz[0]);V[[i,r]]=V[[r,i]];V[:,[r,c]]=V[:,[c,r]]
            V[r,r:]=V[r,r:]*pow(int(V[r,r]),-1,mod)%mod
            ids=np.flatnonzero(V[r+1:,r])+r+1
            for cut in range(0,len(ids),512):
                j=ids[cut:cut+512]
                V[j,r:]=(V[j,r:]-V[j,r,None]*V[r,r:])%mod
            r+=1
        stages.append(r-start)
        assert not np.any(V[r:,r:-1]%p)
        if np.any(V[r:,-1]%p):return ('NO',k+1,stages)
        V[r:,r:]//=p;mod//=p
        if r==len(V) or r==A.shape[1]:break
    return ('pass',stages)

def test(c,d,h,name):
    _,v,s,m,F=c;_,w,t,k,G=d
    keep=np.ones((len(v),len(w)),dtype=bool) if m or k else s[:,None]==t
    sz=(v[:,None]*w[None,:])[keep]
    base=sz.copy();den=(240 if m or k else 120)*h
    assert np.all(sz%((2 if m or k else 1)*h)==0)
    mats=[];rhs=[]
    for i,V in F.items():
        for j,W in G.items():
            if allow[i,j] and (i,j) not in [(0,0),(21,21)]:continue
            K=np.kron(V,W)[:,keep.ravel()]
            # Take only independent rows per layer by exact modular pivoting
            # is unnecessary at these sizes; remove duplicates and common gcds.
            K=np.unique(K,axis=0)
            for row in K:
                val,rem=divmod(int(row@base),den)
                assert not rem
                g=int(np.gcd.reduce(np.abs(row)))
                if not g:continue
                if val%g:
                    print("SINGLE ROW OBSTRUCTION",name,U[i],U[j],val,g,flush=True)
                    return
                mats.append(row//g);rhs.append(val//g)
    M=np.unique(np.column_stack((mats,rhs)),axis=0)
    print(name,"packet unit",h,"equations,variables",len(M),len(base),
          "fractional baseline cells",sum(x%den!=0 for x in base),flush=True)
    for p,e in [(2,9),(3,6),(5,5)]:
        print(p,check(M[:,:-1],M[:,-1],p,e),flush=True)

E={I}; tr={tuple(x^b for x in I) for b in I}
candidates=[('D,B',D,B),('D,D',D,D),('D,A',D,A),('B,B',B,B),
            ('A,B',A,B),('T,B',tr,B),('1,B',E,B)]
V={name:component(name,P,Q) for name,P,Q in candidates}
for a,P,Q in candidates[:4]:
    for b,R,W in candidates:
        n=len(V[a][0])*len(V[b][0])
        if n>1900:continue
        # Exact divisor for left D on layer zero and diagonal A on both layers.
        h=len(P&D)*len(Q&W&A)
        test(V[a],V[b],h,a+' / '+b)
```
