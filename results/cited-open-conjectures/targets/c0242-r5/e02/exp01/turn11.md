```python
from math import comb, gcd, isqrt, log2
from itertools import product
from time import monotonic
import numpy as np
from sympy import primerange

# For reflected child bits L,R, put X=1-L-R and D=L-R.
# Pointwise X^2+D^2=1. The same four endpoint lattice tests split into
# two tests on 1-X and two on D. Their squared radii now share ONE budget.
def kernel(n,a,b,primes,odd):
    m=b-a
    T=np.eye(m,dtype=np.int64)
    index=1
    for p in primes:
        t=n-p
        if not a<=t<b:
            continue
        l=t-a
        j=np.arange(a,t+1,dtype=np.int64)
        z=(n-2*j)%p
        v=np.array([(-1)**(int(i)&1)*comb(t,int(i))%p for i in j],dtype=np.int64)
        if odd:
            v=v*z%p
        w=v*(z*z%p)%p
        assert m*n*n < 2**61 and n**3 < 2**61
        # The large queries have t<2a, distinct fresh pivots, and t>1.
        # Small controls below are chosen with the same properties.
        if l<2:
            return None
        det=int(v[-2]*w[-1]-v[-1]*w[-2])%p
        assert det and np.array_equal(T[l-1:l+1],np.eye(m,dtype=np.int64)[l-1:l+1])
        A=T[:l-1,:l+1]
        s=-(A@v)%p
        h=-(A@w)%p
        inv=pow(det,-1,p)
        u=((s*w[-1]-h*v[-1])%p)*inv%p
        y=((h*v[-2]-s*w[-2])%p)*inv%p
        T[:l-1,l-1]=np.where(2*u>p,u-p,u)
        T[:l-1,l]=np.where(2*y>p,y-p,y)
        T[l-1,l-1]=T[l,l]=p
        index*=p*p
    return T,index

def lll(T):
    A=T[::-1,::-1].copy().astype(object)
    m=len(A)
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
            r=mu[k+1:,k].copy()
            mu[k+1:,k]=mu[k+1:,k-1]-u*r
            mu[k+1:,k-1]=r+f*mu[k+1:,k]
            mu[k,k-1]=f
            A[[k,k-1]]=A[[k-1,k]]
            k=max(1,k-1)
    return [[int(v) for v in row] for row in A]

def dot(u,v):
    return sum(a*b for a,b in zip(u,v))

def prepare(data):
    T,index=data
    B=lll(T[1:,1:])
    m=len(B)
    G=[[dot(B[i],B[j]) for j in range(i+1)] for i in range(m)]
    U=[r[:] for r in B]
    ds=[]
    prev=1
    for k in range(m):
        p=G[k][k]
        assert p>0
        ds.append(p)
        for i in range(k+1,m):
            z=G[i][k]
            for j in range(k+1,i+1):
                G[i][j]=(p*G[i][j]-z*G[j][k])//prev
            U[i]=[(p*x-z*y)//prev for x,y in zip(U[i],U[k])]
        prev=p
    assert ds[-1]==index**2
    return T,B,U,ds,[sum(map(abs,u)) for u in U]

class Budget(Exception):
    pass

def sphere(data,c,radius2,step,accept,account):
    if radius2<0:
        return False
    T,B,U,ds,norm=data
    m=len(B)
    # Exact Babai translation only; it changes no coset.
    for k in reversed(range(m)):
        h=dot(c,U[k]); q=step*ds[k]
        v=(2*h+q)//(2*q)
        if v:
            c=[x-step*v*y for x,y in zip(c,B[k])]
    def visit(k,y,budget,W):
        account[0]+=1
        if account[0]>account[1] or (not (account[0]&255) and monotonic()>account[2]):
            raise Budget
        if k<0:
            return all(-1<=v<=1 for v in y) and accept(tuple(reversed(y)))
        prev=ds[k-1] if k else 1
        scale=ds[k]
        h=dot(U[k],y)
        r=min(norm[k],isqrt(budget*prev))
        q=scale*step
        lo=-((r-h)//q); hi=(h+r)//q
        near=(2*h+q)//(2*q)
        for off in range(max(near-lo,hi-near)+1):
            for z in ((near,) if off==0 else (near-off,near+off)):
                if lo<=z<=hi:
                    v=h-q*z
                    left,rem=divmod(budget*prev-v*v,scale)
                    assert not rem and left>=0
                    WW=[(prev*p+v*u)//scale for p,u in zip(W,U[k])]
                    if sum(map(abs,WW)) < radius2*prev-left:
                        continue
                    yy=[x-step*z*w for x,w in zip(y,B[k])] if z else y
                    if visit(k-1,yy,left,WW):
                        return True
        return False
    return visit(m-1,c,radius2*ds[-1],[0]*m)

def run(n,a,b,primes,cap,stop,strict=False):
    m=b-a
    E=kernel(n,a,b,primes,False)
    O=kernel(n,a,b,primes,True)
    if E is None or O is None:
        # l=0 or 1 forces each of the outer pair sums to vanish in the
        # even projection; only use this shortcut on nondegenerate rows.
        for p in primes:
            if a<=n-p<=min(b-1,a+1):
                t=n-p
                assert comb(t,a)%p
                if t>a:
                    assert ((n-2*a)**2-(n-2*t)**2)%p
                return "dead",0,0
        raise AssertionError
    E,O=prepare(E),prepare(O)
    account=[0,cap,stop]
    # If |D|^2 > h, look for a short even-coset vector. In strict
    # controls check every such vector against the actual odd congruences.
    h=m//2
    def odd_for_X(x):
        J=[i for i,v in enumerate(x) if not v]
        if not strict:
            return True
        for signs in product((-1,1),repeat=len(J)):
            if all(sum(s*(-1)**((a+i)&1)*comb(n,a+i)*(n-2*(a+i))**k
                       for i,s in zip(J,signs))%p==0
                   for p in primes if a<=n-p<b for k in (1,3)):
                return True
        return False
    supports=set()
    try:
        for e in (1,2):
            c=[1-e*int(v) for v in E[0][0,:0:-1]]
            if sphere(E,c,m-h-1-(1-e)**2,1,
                      lambda tail,e=e:odd_for_X((1-e,)+tail),account):
                return "short_even_local",account[0],0

        # Otherwise enumerate the short D vectors. Given their support,
        # S=1-D^2 (mod 2) is NOT the parity rule: S is ODD exactly on
        # supp(D). Odd triangular pivots give a particular S of that
        # parity; the remaining even-coset lattice has doubled spacing.
        def test_support(sup):
            if sup in supports:
                return False
            supports.add(sup)
            e=1 if sup&1 else 2
            T=E[0]
            s=[e*int(v) for v in T[0]]
            for j in range(1,m):
                if (s[j]^(sup>>j))&1:
                    s=[x+int(y) for x,y in zip(s,T[j])]
            assert all((v&1)==((sup>>j)&1) for j,v in enumerate(s))
            c=[1-v for v in reversed(s[1:])]
            return sphere(E,c,m-sup.bit_count()-(1-e)**2,2,lambda x:True,account)
        for first in (0,1):  # D -> -D leaves its support unchanged.
            c=[-first*int(v) for v in O[0][0,:0:-1]]
            def consume(tail,first=first):
                sup=first+sum(1<<j for j,v in enumerate(tail,1) if v)
                return test_support(sup)
            if sphere(O,c,h-first,1,consume,account):
                return "paired_local",account[0],len(supports)
        return "dead",account[0],len(supports)
    except Budget:
        return "cut",account[0],len(supports)

checks=pos=neg=0
for n in (54,66,82,96):
    ps=list(reversed(list(map(int,primerange(n//2+1,n+1)))))
    for a in range(9,n//2-6,3):
        b=a+5
        use=[p for p in ps if a<=n-p<b]
        if not use:
            continue
        ks=[k for j in range(a,b) for k in (j,n-j)]
        cols=[[(-1)**(k&1)*comb(n,k)*(n-2*k)**v for k in ks] for v in range(4)]
        truth=any(any(x[:2]) and all(dot(row,x)%p==0 for p in use for row in cols)
                  for x in product((0,1),repeat=len(ks)))
        st,_,_=run(n,a,b,ps,100000,monotonic()+10,True)
        assert st!="cut" and (st!="dead")==truth,(n,a,st,truth)
        checks+=1;pos+=truth;neg+=not truth
print("joint_boolean_oracles",checks,"local_positive",pos,"local_negative",neg,flush=True)

n=8194
ps=list(reversed(list(map(int,primerange(n//2+1,n+1)))))
roots=[202,802,1674,1675,1676,2214,2215,2216,2217,2218,2219,2572,2573,2574,2575,2576,2577]
pending=set(roots)
def choices(a):
    s=0; opts=[]
    for p in ps:
        t=n-p
        if t<a:
            continue
        if t-a>108:
            break
        s+=2*log2(p)
        m=t-a+1
        if m>=12:
            opts.append((s/m-0.017*m,m))
    return sorted(opts,reverse=True)

opts={a:choices(a) for a in roots}
deadline=monotonic()+239
for rank,cap in ((0,95000),(1,100000),(2,150000)):
    for a in sorted(pending,key=lambda r:opts[r][rank],reverse=True):
        if monotonic()>deadline-3:
            break
        length=opts[a][rank][1]
        st,nodes,supports=run(n,a,a+length,ps,cap,min(deadline,monotonic()+9))
        if st=="dead":
            pending.remove(a)
        print("n",n,"first_child_pair",a,"length",length,"status",st,
              "nodes",nodes,"short_odd_supports_examined",supports,flush=True)
    if not pending or monotonic()>deadline-3:
        break
print("remaining_first_child_pairs",sorted(pending),flush=True)
```
