```python
from itertools import permutations, accumulate
from collections import Counter
from fractions import Fraction
from math import factorial
import numpy as np
from sympy import isprime, primitive_root

def parts(n,m,cap):
    if not n:
        yield ()
    elif m:
        for i in range(min(n,cap),0,-1):
            for r in parts(n-i,m-1,i):
                yield (i,)+r

def conj(a):
    return tuple(sum(i>=j for i in a) for j in range(1,max(a)+1))

def dom(a,b):
    return all(x>=y for x,y in zip(accumulate(a+(0,)*len(b)),accumulate(b+(0,)*len(a))))

def recover(mu,target=None):
    n=sum(mu)
    cells=[(r-j,1+sum(s>=j for s in mu[h+1:]))
           for h,r in enumerate(mu) for j in range(1,r+1)]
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
        else: raise ArithmeticError("no regular interpolation coset")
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
            w=roots[(-np.arange(h)*(M//sz))%M]
            V=Y.reshape(len(outputs),-1,sz)
            left=V[:,:,:h].copy()
            right=V[:,:,h:]*w%p
            V[:,:,:h]=(left+right)%p
            V[:,:,h:]=(left-right)%p
            sz*=2
        scale=np.array([pow(M,-1,p)*pow(c,-i,p)%p for i in range(M)],dtype=np.int64)
        Y=Y*scale%p
        mi=pow(modulus,-1,p)
        for j in range(len(outputs)):
            CRT[j]=[a+modulus*(((int(b)-a)*mi)%p) for a,b in zip(CRT[j],Y[j])]
        modulus*=p
    results=[]
    for lam,coeff in zip(outputs,CRT):
        coeff=[v if 2*v<=modulus else v-modulus for v in coeff]
        assert max(map(abs,coeff))<=bound and not any(coeff[A+k*B+1:])
        b=[coeff[j*k:(j+1)*k] for j in range(B+1)]
        assert all(b[j][i]==(-1)**n*b[B-j][A-i] for j in range(B+1) for i in range(k))
        p1=[1]
        for _,v in cells:
            t=p1+[0]*v
            for h,y in enumerate(p1): t[h+v]-=y
            p1=t
        C=sum(b[0])
        assert [sum(row) for row in b]==[C*u for u in p1]
        L=sum(abs(sum(row[:i+1])-sum(row)) for row in b for i in range(A))
        results.append((mu,lam,A,B,C,L,b))
    return results

def scalar_row(b,k,n):
    A=len(b[0])-1
    B=len(b)-1
    D=A+k*B-n
    v=[0]*(D+n+1)
    for j,row in enumerate(b):
        for i,c in enumerate(row):
            v[k*j+i]+=c
    for _ in range(n):
        v=list(accumulate(v))
    assert not any(v[D+1:])
    v=v[:D+1]
    assert v==v[::-1]
    return v

def differences(v):
    while v:
        yield v[0]
        v=[y-x for x,y in zip(v,v[1:])]

def test(r,ix):
    mu,lam,A,B,C,L,b=r
    n=sum(mu)
    assert all(v>=0 for v in b[0])
    beta=Fraction(B,2)
    assert Fraction(A-n,2)<=beta-1
    rat=(n-1)*L*beta**(n-2)/C
    K=-(-rat.numerator//rat.denominator)
    assert K*(B-2)>=A+n-2
    skipped={3,4} if 1<=ix<=48 else {2} if ix==49 else set()
    small=[0,0,0]
    van=[]
    neg=[]
    for k in range(1,A+1):
        if k in skipped: continue
        v=scalar_row(b,k,n)
        if not any(v): van.append(k)
        for d,c in enumerate(v):
            small[(c>0)-(c<0)+1]+=1
            if c<0 and len(neg)<3: neg.append((k,d,c))
    base=A+1
    v={k:scalar_row(b,k,n) for k in range(base,base+n)}
    counts=[[0,0,0],[0,0,0]]
    bad=[]
    def record(tp,loc,c):
        counts[tp][(c>0)-(c<0)+1]+=1
        if c<0 and len(bad)<4: bad.append((tp,loc,str(c)))
    for j in range(B//2+1):
        for u in range(A):
            line=[v[k][j*k+u] for k in range(base,base+n)]
            for a,c in enumerate(differences(line)):
                record(0,(j,u,a),c)
        along_y=[list(differences([v[base+x+y][j*(base+x+y)+A+x]
                                   for y in range(n-x)])) for x in range(n)]
        for t in range(n):
            for a,c in enumerate(differences([along_y[x][t] for x in range(n-t)])):
                record(1,(j,a,t),c)
    d=(A+base*B-n)//2
    return dict(ix=ix,K=K,small=small,van=van,neg=neg,delta=counts,bad=bad,
                checkpoint=[base,d,v[base][d]])

cases=(recover((4,3,2,1),(3,2,2,2,1))+
       recover((4,3,3,3,2,1))+
       recover((8,4,4),(6,6,3,1)))
out=[test(r,i) for i,r in enumerate(cases)]
for ix in [0,49]:
    print("TARGET",out[ix])
tall=out[1:49]
print("TALL cutoff min,max",min(z['K'] for z in tall),max(z['K'] for z in tall))
print("TALL direct neg,zero,pos",*[sum(z['small'][i] for z in tall) for i in range(3)])
print("TALL windows and gaps neg,zero,pos",
      [[sum(z['delta'][j][i] for z in tall) for i in range(3)] for j in range(2)])
print("TALL bad targets",[(z['ix'],z['bad'][:1],z['neg'][:1]) for z in tall if z['bad'] or z['neg']])
print("TALL vanishing k profiles",Counter(tuple(z['van']) for z in tall))
print("TALL witness",out[17])
```
