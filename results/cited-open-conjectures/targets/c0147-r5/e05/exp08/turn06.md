```python
from itertools import permutations, accumulate
from collections import Counter
from functools import cache
from math import comb, factorial
from hashlib import sha256
import json
import numpy as np
from sympy import isprime, primitive_root

def parts(n,m,cap):
    if n==0:
        yield ()
    elif m:
        for i in range(min(n,cap),0,-1):
            for r in parts(n-i,m-1,i):
                yield (i,)+r

def conj(a):
    return tuple(sum(i>=j for i in a) for j in range(1,max(a)+1))

def dom(a,b):
    return all(x>=y for x,y in zip(accumulate(a+(0,)*len(b)),accumulate(b+(0,)*len(a))))

def recover(mu,target):
    n=sum(mu)
    cells=[(s-j,1+sum(t>=j for t in mu[i+1:]))
           for i,s in enumerate(mu) for j in range(1,s+1)]
    A,B=map(sum,zip(*cells))
    k=A+1
    dual=target is None
    lo,hi=(conj(mu),(n,)) if dual else (target,mu)
    m=len(lo)
    I=sorted(a for a in parts(n,m,n) if dom(a,lo) and dom(hi,a))
    idx={a:i for i,a in enumerate(I)}
    delta=tuple(reversed(range(m)))
    perms=[(p,(-1)**sum(p[i]<p[j] for i in range(m) for j in range(i+1,m)))
           for p in permutations(delta)]
    qa,ta=(k,1) if dual else (1,k)
    E=[]
    rows=[]
    for a in I:
        ap=a+(0,)*(m-len(a))
        E.append(tuple(qa*x+ta*y for x,y in zip(ap,delta)))
        row={}
        for p,sg in perms:
            u=tuple(x+y-z for x,y,z in zip(ap,delta,p))
            if min(u)<0: continue
            j=idx.get(tuple(sorted(filter(None,u),reverse=True)))
            if j is None: continue
            if j not in row: row[j]=[0,Counter()]
            row[j][0]+=sg
            for x,y in zip(u,p): row[j][1][qa*x+ta*y]+=sg
        rows.append(row)
    outputs=[conj(a) for a in I] if dual else [target]
    M=1<<(A+k*B).bit_length()
    bound=max(factorial(len(l))*(2*len(l))**n for l in outputs)
    rev=np.array([int(f'{i:0{M.bit_length()-1}b}'[::-1],2) for i in range(M)])
    CRT=[[0]*M for _ in outputs]
    modulus=1
    trial=(2**29)//M
    while modulus<=2*bound:
        trial+=1
        p=M*trial+1
        if not isprime(p): continue
        g=int(primitive_root(p))
        root=pow(g,(p-1)//M,p)
        roots=np.array([pow(root,i,p) for i in range(M)],dtype=np.int64)
        for shift in range(1,100):
            c=pow(g,shift,p)
            x=roots*c%p
            xp=[np.ones(M,dtype=np.int64)]
            for _ in range(max(max(max(e) for e in E),max(u+k*v for u,v in cells),
                               max(h for row in rows for _,ct in row.values() for h in ct))):
                xp.append(xp[-1]*x%p)
            ev=[sum(xp[h] for h in e)%p for e in E]
            ix=0 if dual else len(I)-1
            base=ev[ix]
            if all(j==ix or np.all(v!=base) for j,v in enumerate(ev)): break
        else: raise ArithmeticError
        def inv(v):
            r=xp[0].copy()
            e=p-2
            while e:
                if e&1: r=r*v%p
                v=v*v%p
                e//=2
            return r
        def H(entry):
            s,ct=entry
            return (sum(v*xp[h] for h,v in ct.items() if v)-s*base)%p
        z=[None]*len(I)
        z[ix]=xp[0]
        if dual:
            for j in range(1,len(I)):
                v=sum(z[i]*H(rows[i][j])%p for i in range(j) if j in rows[i])
                z[j]=(-v*inv((ev[j]-base)%p))%p
            vals=z
        else:
            for i in reversed(range(ix)):
                v=sum(z[j]*H(entry)%p for j,entry in rows[i].items() if j>i)
                z[i]=(-v*inv((ev[i]-base)%p))%p
            vals=[sum(s*z[j] for j,(s,_) in rows[0].items())%p]
        cell=xp[0].copy()
        for u,v in cells: cell=cell*(1-xp[u+k*v])%p
        Y=(np.stack(vals)*cell%p)[:,rev].copy()
        sz=2
        while sz<=M:
            h=sz//2
            V=Y.reshape(len(outputs),-1,sz)
            left=V[:,:,:h].copy()
            right=V[:,:,h:]*roots[(-np.arange(h)*(M//sz))%M]%p
            V[:,:,:h],V[:,:,h:]=(left+right)%p,(left-right)%p
            sz*=2
        Y=Y*np.array([pow(M,-1,p)*pow(c,-i,p)%p for i in range(M)],dtype=np.int64)%p
        mi=pow(modulus,-1,p)
        for j in range(len(outputs)):
            CRT[j]=[a+modulus*(((int(b)-a)*mi)%p) for a,b in zip(CRT[j],Y[j])]
        modulus*=p
    tables={}
    for lam,coeff in zip(outputs,CRT):
        coeff=[v if 2*v<=modulus else v-modulus for v in coeff]
        assert max(map(abs,coeff))<=bound and not any(coeff[A+k*B+1:])
        b=[coeff[j*k:(j+1)*k] for j in range(B+1)]
        assert all(b[j][i]==(-1)**n*b[B-j][A-i] for j in range(B+1) for i in range(k))
        assert min(b[0])>=0
        tables[lam]=b
    return tables

# Expand each t-row at q=1 up to order H-1. Bound the last
# residual by moving only its negative coefficients to q^0.
def weights(b,H):
    w=[[] for _ in range(H+1)]
    for row in b:
        v=row
        for s in range(H):
            c=sum(v)
            w[s].append(c)
            v=[u-c for u in list(accumulate(v))[:-1]]
        w[H].append(sum(min(0,u) for u in v))
    return w

@cache
def block(a,s,n):
    r=n-1-s
    f=np.array([[1]],dtype=object)
    for t in range(1,r+1):
        g=np.zeros((t+1,t+1),dtype=object)
        g[:-1,:-1]+=t*f
        g[1:,:-1]+=a*f
        g[:-1,1:]+=(t-1)*f
        g[1:,1:]+=(a+1)*f
        f=g
    out=np.zeros((n,n),dtype=object)
    for i in range(s+1):
        out[:r+1,i:i+r+1]+=(factorial(n-1)//factorial(r)*comb(s,i))*f
    return out

@cache
def translation(n,K):
    return np.array([[comb(i,a)*K**(i-a) if i>=a else 0 for i in range(n)]
                     for a in range(n)],dtype=object)

def cutoff(b,n,H):
    A,B=len(b[0])-1,len(b)-1
    w=weights(b,H)
    boxes=[]
    for j in range(1,B//2+1):
        f=sum(w[s][l]*block(j-l,s,n) for s in range(H+1) for l in range(j+1)
              if w[s][l])
        boxes.append(f[:,:1] if 2*j==B and A==n else f)
    P=np.concatenate(boxes,axis=1)
    K=max(1,(A-n)//2+1)
    assert (B%2)*K+(A-n)<2*K
    # A failing z-column gives a lower bound on the common shift.
    # Solve that one-column problem first, then recheck every column.
    while True:
        coeff=translation(n,K)@P
        if np.all(coeff>=0):
            return K,int(np.count_nonzero(coeff)),coeff.size
        a,i=np.unravel_index(np.argmin(coeff),coeff.shape)
        v=P[:,i]
        lo,hi=K,2*K
        while np.any(translation(n,hi)@v<0):
            hi*=2
            assert hi<10**32
        while hi-lo>1:
            mid=(hi+lo)//2
            if np.all(translation(n,mid)@v>=0): hi=mid
            else: lo=mid
        K=hi

def direct(b,n,stop,skip):
    A,B=len(b[0])-1,len(b)-1
    zero=pos=0
    van=[]
    for k in range(1,stop):
        if k in skip: continue
        D=A+B*k-n
        d=D//2
        v=[0]*(d+1)
        for j in range(min(B,d//k)+1):
            for i,c in enumerate(b[j][:d-j*k+1]):
                v[j*k+i]+=c
        for _ in range(n): v=list(accumulate(v))
        assert min(v)>=0,(k,next((i,c) for i,c in enumerate(v) if c<0))
        z=2*v.count(0)-int(D%2==0 and v[-1]==0)
        zero+=z
        pos+=D+1-z
        if z==D+1: van.append(k)
    return zero,pos,tuple(van)

for mu,target,digest,skip in [
    ((4,3,2,1),(3,2,2,2,1),'d1814d40bb15dcc07142d5de98945506071d201232c74361a8f4d3695cf43648',set()),
    ((4,3,3,3,2,1),None,'7b7fa14358cd039ddc3486647afc05ff826dfe8e26a93346c135dbc3853d42cf',{3,4}),
    ((8,4,4),(6,6,3,1),'e6e1513f3f8072d64fe4d3f3379378f6180cb1f6d994b93d555302e5a1fd0d1a',{2})]:
    n=sum(mu)
    tables=recover(mu,target)
    assert sha256(json.dumps(sorted(tables.items()),separators=(',',':')).encode()).hexdigest()==digest
    data=[]
    for lam,b in sorted(tables.items()):
        first=cutoff(b,n,1)
        deep=cutoff(b,n,n-1)
        K=min(first[0],deep[0])
        finite=direct(b,n,K,skip) if K<=400 else None
        data.append((lam,first,deep,finite))
    print("mu",mu,"targets",len(data),flush=True)
    for col,name in [(1,"one-sided q=1"),(2,"Taylor q=1")]:
        vs=[r[col] for r in data]
        print(name,"cutoff range",min(v[0] for v in vs),max(v[0] for v in vs),
              "positive/nonnegative certificate entries",sum(v[1] for v in vs),sum(v[2] for v in vs),
              "largest cutoff at",max(data,key=lambda r:r[col][0])[0],flush=True)
    good=[r for r in data if r[3] is not None]
    print("direct exceptions completed",len(good),"zero,positive",sum(r[3][0] for r in good),
          sum(r[3][1] for r in good),"vanishing",Counter(r[3][2] for r in good),flush=True)
    print("joint cutoff histogram",sorted(Counter(min(r[1][0],r[2][0]) for r in data).items()),flush=True)
```
