```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import numpy as np

# Make the nonrealizable Pappus resolution itself the quotient at a
# NONEMPTY cyclic flat K, and require two independent projected local blocks.
pts = [(0,0,1),(1,0,1),(3,0,1),(0,1,1),(2,1,1),(7,1,1),
       (2,1,3),(21,3,10),(19,2,7)]
@lru_cache(None)
def pap(t):
    if sorted(t)==[6,7,8]:
        return (-1)**sum(x>y for i,x in enumerate(t) for y in t[i+1:])
    (x,y,z),(a,b,c),(u,v,w)=[pts[i] for i in t]
    d=x*(b*w-c*v)-y*(a*w-c*u)+z*(a*v-b*u)
    return (d>0)-(d<0)
def lift(ch,e,t):
    if len(set(t))!=len(t): return 0
    for i in ([t.index(e)] if e in t else sorted(range(len(t)),key=t.__getitem__)):
        v=(-1)**(len(t)-1-i)*ch(t[:i]+t[i+1:])
        if v: return v
    return 0
@lru_cache(None)
def N(t):
    return (-1)**t.count(10)*lift(pap,9,tuple(min(i,9) for i in t))
@lru_cache(None)
def M(t):
    return lift(N,12,t)
def gp3(ch,n,r):
    checks=0
    for A in combinations(range(n),r-2):
        for a,b,c,d in combinations(sorted(set(range(n))-set(A)),4):
            s={ch(A+(a,b))*ch(A+(c,d)),-ch(A+(a,c))*ch(A+(b,d)),
               ch(A+(a,d))*ch(A+(b,c))}
            assert (1 in s)==(-1 in s)
            checks+=1
    return checks
def cocircuits(ch,n,r):
    out=set()
    for B in combinations(range(n),r-1):
        v=[ch(B+(i,)) for i in range(n)]
        s=sum(1<<i for i,x in enumerate(v) if x)
        a=sum(1<<i for i,x in enumerate(v) if x>0)
        if s: out.update(((a,s),(a^s,s)))
    return sorted(out)
def support(q,cc):
    z=0
    for a,s in cc:
        if q&s==a: z|=s
    return z
def mask(t): return sum(1<<i for i in t)
def subsets(s):
    t=s
    while True:
        yield t
        if not t: break
        t=(t-1)&s

print("three-term GP checks",gp3(pap,9,3),gp3(N,12,4),gp3(M,13,5))
J=(1<<9)-1
K=7<<9
I=J|K
g=1<<12
nc=cocircuits(N,12,4)
mc=cocircuits(M,13,5)
pc=cocircuits(pap,9,3)
cc=[(a,s) for a,s in nc if not s&K]
assert set(cc)==set(pc)
for a,s in mc:
    if a&g:
        zero=tuple(i for i in range(12) if not s>>i&1)
        assert len(zero)==4 and N(zero)
F=[q for q in range(I+1) if support(q|g,mc)==I|g]
U=[q for q in F if any(q&s==a for a,s in nc)]
ui={q:i for i,q in enumerate(U)}
local=sorted({q&K for q in F})
lu=[q for q in local if any(s&K and q&s&K==a&K for a,s in nc)]
lb=sorted(set(local)-set(lu))
T0=[t for t in range(J+1) if support(t,pc)==J]
pos=[t for t in T0 if t&1]
T=pos+[J^t for t in pos]
ti={t:i for i,t in enumerate(T)}
assert set(T)==set(T0) and all(t|v in ui for t in T for v in local)
db=[i for i,t in enumerate(pos) if not any(not s&1 and t&s==a for a,s in pc)]
bases=[mask(x) for x in combinations(range(9),3) if pap(x)]
beta=sum((-1)**s.bit_count()*(3-max((s&b).bit_count() for b in bases))
         for s in subsets(J))
# Dual rank on K for U_{1,3}.
mu=sum((-1)**s.bit_count() for s in subsets(K)
       if s.bit_count()+int(bool(K^s))-1==2)
assert (len(db),len(lb))==(beta,mu)
print("|F|,|U|,|B|",len(F),len(U),len(F)-len(U),
      "central topes, beta, local (B,U), dual mu",len(T),beta,(len(lb),len(lu)),mu)

little_cache={}
witness={}
shapes=Counter()
for col,q in enumerate(U):
    if q&K not in lb: continue
    choices=[]
    for a,s in pc:
        if q&s!=a: continue
        L=J^s
        little=little_cache.setdefault(L,tuple(sorted({t&L for t in T})))
        choices.append(((q&L not in little,L.bit_count()),a,L,little))
    shape,a,L,little=max(choices)
    assert L!=J and all(a|v in ti for v in little)
    witness[col]=(a,L,little)
    shapes[shape]+=1
print("surviving columns by (needs interpolation, |L|)",sorted(shapes.items()),flush=True)

p=1000003
def rank(A):
    A=A.copy()%p
    k=0
    for j in range(A.shape[1]):
        h=np.flatnonzero(A[k:,j])
        if not len(h): continue
        i=k+int(h[0]); A[[k,i]]=A[[i,k]]
        z=A[k+1:,j]*pow(int(A[k,j]),-1,p)%p
        A[k+1:,j+1:] = (A[k+1:,j+1:]-z[:,None]*A[k,j+1:])%p
        k+=1
    return k
def inverse(A):
    n=len(A)
    W=np.hstack((A,np.eye(n,dtype=np.int64)))%p
    for j in range(n):
        h=np.flatnonzero(W[j:,j])
        assert len(h),("singular denominator",n,j)
        i=j+int(h[0]); W[[i,j]]=W[[j,i]]
        W[j]=W[j]*pow(int(W[j,j]),-1,p)%p
        v=W[:,j].copy(); v[j]=0
        W=(W-v[:,None]*W[j])%p
    return W[:,n:]
def gram(rows,cols,mon):
    return mon[np.bitwise_xor.outer(np.asarray(rows,dtype=np.int64),
                                    np.asarray(cols,dtype=np.int64))]
def tangent(A,words):
    return A*(np.bitwise_xor.outer(words,words)&1)

for sign in [1,-1]:
    w=[2,3,5,7,11,13,17,19,23,29,31,37]
    other=1
    for v in w[1:9]: other=other*v%p
    w[0]=sign*pow(other,-1,p)%p
    mon=np.ones(I+1,dtype=np.int64)
    for z in range(1,I+1):
        e=z&-z
        mon[z]=mon[z^e]*w[e.bit_length()-1]%p
    assert mon[J]==sign%p
    V=gram(U,U,mon)
    C=gram(T,T,mon)

    # Construct, not merely count, the central null rows at this divisor.
    A=gram(pos,pos,mon)
    D=inverse(A)[db]
    rec=np.array([pow(int(x),-1,p) for x in mon],dtype=np.int64)
    eye=np.eye(len(pos),dtype=np.int64)[db]
    assert np.array_equal(D@gram(pos,pos,rec)%p,eye)  # affine decone dimension 2
    H=np.hstack((D,-sign*D))%p
    assert not np.any(H@C%p)
    assert rank(H@tangent(C,T)%p@H.T%p)==beta

    proj=gram(lb,lu,mon)@inverse(gram(lu,lu,mon))%p
    lp=(gram(lb,[q&K for q in U],mon)-proj@gram(lu,[q&K for q in U],mon))%p
    coeff=np.zeros((len(T),len(U)),dtype=np.int64)
    invL={}
    for col,(a,L,little) in witness.items():
        if L not in invL: invL[L]=inverse(gram(little,little,mon))
        coeff[[ti[a|v] for v in little],col]=(invL[L]@gram(little,[U[col]&L],mon)%p)[:,0]
    kernels=[]
    for i,b in enumerate(lb):
        R=np.zeros((len(T),len(U)),dtype=np.int64)
        R[np.arange(len(T)),[ui[t|b] for t in T]]=1
        for u,c in zip(lu,proj[i]):
            R[np.arange(len(T)),[ui[t|u] for t in T]]=-c
        assert np.array_equal(R@V%p,C@(coeff*lp[i]%p)%p)
        kernels.append(H@R%p)
    G=np.vstack(kernels)
    assert not np.any(G@V%p)
    result=(len(T)-rank(C),rank(G),len(U)-rank(V),
            rank(G@tangent(V,U)%p@G.T%p),len(F)-rank(gram(F,F,mon)))
    print("b_J =",sign,": central nullity, lifted rank, U nullity, transverse rank, full nullity",
          result,flush=True)
    assert result==(beta,beta*mu,beta*mu,beta*mu,0)
```
