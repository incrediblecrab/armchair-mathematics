```python
from math import comb, gcd, isqrt, log2, prod
from itertools import product
from time import monotonic
from sympy import primerange
import numpy as np

# Pull the two even child moments back to the ternary endpoint block.
# Each new prime has two fresh pivot columns, so the unreduced kernel
# basis is triangular with small entries. No approximate LLL decision
# is used to discard a vector.
def kernel(n,a,b):
    m=b-a
    B=np.eye(m,dtype=np.int64)
    tests=[]
    index=1
    for p in reversed(list(map(int,primerange(max(n//2+1,n-b+1),n-a+1)))):
        t=n-p
        l=t-a
        v=np.array([(-1)**(j&1)*comb(t,j)%p for j in range(a,t+1)],dtype=np.int64)
        w=v*((n-2*np.arange(a,t+1,dtype=np.int64))**2%p)%p
        if l==0:
            assert v[0]%p
            return None
        D=int(v[-2]*w[-1]-v[-1]*w[-2])%p
        assert D
        if l==1:
            return None
        assert np.array_equal(B[l-1:l+1],np.eye(m,dtype=np.int64)[l-1:l+1])
        A=B[:l-1,:l+1]
        s=-(A@v)%p
        z=-(A@w)%p
        inv=pow(D,-1,p)
        x=((s*w[-1]-z*v[-1])%p)*inv%p
        y=((z*v[-2]-s*w[-2])%p)*inv%p
        B[:l-1,l-1]=np.where(2*x>p,x-p,x)
        B[:l-1,l]=np.where(2*y>p,y-p,y)
        B[l-1,l-1]=B[l,l]=p
        index*=p*p
        tests.append((p,v,w))
    for p,v,w in tests:
        assert not np.any(B[:,:len(v)]@v%p) and not np.any(B[:,:len(w)]@w%p)
    assert B[0,0]==1 and not np.any(B[1:,0])
    return B,index

def lll_triangular(T):
    A=T[::-1,::-1].copy().astype(object)
    m=len(A)
    assert not np.any(np.triu(A,1))
    diag=np.array(A.diagonal(),dtype=float)
    mu=np.array(A,dtype=float)/diag
    d=diag**2
    k=1
    while k<m:
        for j in range(k-1,-1,-1):
            z=round(float(mu[k,j]))
            if z:
                A[k]-=z*A[j]
                mu[k,:j]-=z*mu[j,:j]
                mu[k,j]-=z
        u=mu[k,k-1]
        h=d[k]+u*u*d[k-1]
        if h>=0.985*d[k-1]:
            k+=1
        else:
            f=u*d[k-1]/h
            d[k],d[k-1]=d[k]*d[k-1]/h,h
            mu[[k,k-1],:k-1]=mu[[k-1,k],:k-1]
            right=mu[k+1:,k].copy()
            mu[k+1:,k]=mu[k+1:,k-1]-u*right
            mu[k+1:,k-1]=right+f*mu[k+1:,k]
            mu[k,k-1]=f
            A[[k,k-1]]=A[[k-1,k]]
            k=max(1,k-1)
    return [[int(v) for v in row] for row in A]

def dot(u,v):
    return sum(a*b for a,b in zip(u,v))

def exact_gs(B):
    m=len(B)
    G=[[dot(B[i],B[j]) for j in range(i+1)] for i in range(m)]
    U=[r[:] for r in B]
    d=[]
    prev=1
    for k in range(m):
        p=G[k][k]
        assert p>0
        d.append(p)
        for i in range(k+1,m):
            z=G[i][k]
            for j in range(k+1,i+1):
                G[i][j]=(p*G[i][j]-z*G[j][k])//prev
            U[i]=[(p*x-z*y)//prev for x,y in zip(U[i],U[k])]
        prev=p
    return U,d

class Cut(Exception):
    pass

def local(n,a,b,first,cap,all_solutions=False,deadline=None):
    data=kernel(n,a,b)
    if data is None:
        return [],0
    T,I=data
    B=lll_triangular(T[1:,1:])
    U,d=exact_gs(B)
    assert d[-1]==I*I
    m=len(B)
    # At recursive depth k each coordinate is fixed modulo this gcd.
    # Test containment in the actual box as well as in its enclosing ball.
    mods=[]
    g=[0]*m
    for row in B:
        g=[gcd(h,x) for h,x in zip(g,row)]
        mods.append([(j,h) for j,h in enumerate(g) if h!=1])
    nodes=0
    found=[]
    def visit(k,y,budget,e):
        nonlocal nodes
        nodes+=1
        if nodes>cap or (deadline and not (nodes&1023) and monotonic()>deadline):
            raise Cut
        if k<0:
            if all(-1<=h<=1 for h in y):
                found.append((e,)+tuple(1-h for h in reversed(y)))
                return not all_solutions
            return False
        for j,g in mods[k]:
            if g:
                h=y[j]%g
                if 1<h<g-1:
                    return False
            elif abs(y[j])>1:
                return False
        prev=d[k-1] if k else 1
        h=dot(U[k],y)
        r=isqrt(budget*prev)
        scale=d[k]
        lo=-((r-h)//scale)
        hi=(h+r)//scale
        near=(2*h+scale)//(2*scale)
        for off in range(max(near-lo,hi-near)+1):
            for z in ((near,) if off==0 else (near-off,near+off)):
                if lo<=z<=hi:
                    num=budget*prev-(h-z*scale)**2
                    left,rem=divmod(num,scale)
                    assert rem==0 and left>=0
                    yy=[v-z*w for v,w in zip(y,B[k])] if z else y
                    if visit(k-1,yy,left,e):
                        return True
        return False
    for e in first:
        y=[1-e*int(v) for v in T[0,:0:-1]]
        if visit(m-1,y,m*d[-1],e):
            break
    return found,nodes

checks=hits=0
for n in (24,36,52):
    for a in range(0,n//2-8,3):
        b=a+7
        ps=list(map(int,primerange(max(n//2+1,n-b+1),n-a+1)))
        C=[((-1)**(j&1)*comb(n,j),n-2*j) for j in range(a,b)]
        expected={x for x in product((0,1,2),repeat=b-a) if x[0] and
                  all(sum(e*c*z**k for e,(c,z) in zip(x,C))%p==0
                      for p in ps for k in (0,2))}
        got,_=local(n,a,b,(1,2),200000,True)
        assert set(got)==expected and len(got)==len(expected),(n,a)
        checks+=1
        hits+=len(got)
print("exact_coset_oracles",checks,"ternary_local_matches",hits,flush=True)

n=8194
roots=[202,203,204,205,206,207,208,209,210,211,406,407,802,803,804,805,912,913,914,915,916,917,1092,1093,1094,1095,1248,1249,1250,1251,1252,1253,1674,1675,1676,1677,1678,1679,1680,1681,1682,1683,1774,1775,1998,1999,2000,2001,2214,2215,2216,2217,2218,2219,2220,2221,2416,2417,2418,2419,2420,2421,2572,2573,2574,2575,2576,2577,2578,2579,2580,2581,2582,2583,3048,3049,3050]
pending=set(roots)
primes=list(map(int,primerange(n//2+1,n+1)))
deadline=monotonic()+240
# Favor dense blocks, but account for the enumeration cost of extra
# dimensions. The score selects the question, not its answer.
def options(a):
    score=0
    out=[]
    for p in reversed(primes):
        t=n-p
        if t<a:
            continue
        if t-a>115:
            break
        score+=2*log2(p)
        length=t-a+1
        if length>=12:
            out.append((score/length-0.017*length,length))
    return sorted(out,reverse=True)

opts={a:options(a) for a in roots}
ordered=sorted(roots,key=lambda a:opts[a][0],reverse=True)
for turn in range(2):
    exhausted=[]
    cut=match=0
    for a in ordered:
        if a not in pending or monotonic()>deadline-2:
            continue
        score,length=opts[a][turn]
        try:
            ans,nodes=local(n,a,a+length,(1,2),70000,deadline=deadline)
            if ans:
                match+=1
            else:
                exhausted.append((a,length,nodes))
                pending.remove(a)
        except Cut:
            cut+=1
        if len(exhausted) and len(exhausted)%12==0 and not ans if False else False:
            pass
    print("n",n,"pass",turn+1,"newly_exhausted_(first_pair,block_length,nodes)",exhausted,
          "local_matches_only",match,"budget_cutoffs",cut,"unresolved",len(pending),flush=True)
    if not pending or monotonic()>deadline-2:
        break
print("remaining_first_child_pairs",sorted(pending),flush=True)
```
