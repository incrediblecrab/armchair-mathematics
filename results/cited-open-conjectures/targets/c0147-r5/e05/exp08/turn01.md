```python
from itertools import permutations
from collections import defaultdict, Counter
from math import factorial, prod
from pathlib import Path
import tempfile, json
import numpy as np
from sympy import isprime, primitive_root

def parts(n, m, cap=None):
    if not n:
        yield ()
    elif m:
        for i in range(min(n, n if cap is None else cap), 0, -1):
            for r in parts(n-i, m-1, i):
                yield (i,)+r

def conj(a):
    return tuple(sum(i >= j for i in a) for j in range(1, max(a)+1))

def dom(a,b):
    return all(sum(a[:j]) >= sum(b[:j]) for j in range(1,max(len(a),len(b))+1))

def recover(mu, target=None):
    # With target=None, use dual Cauchy and a left eigenvector in four variables.
    dual = target is None
    n = sum(mu)
    cells = [(r-j, 1+sum(s>=j for s in mu[h+1:]))
             for h,r in enumerate(mu) for j in range(1,r+1)]
    A,B = map(sum,zip(*cells))
    k=A+1
    lo,hi = (conj(mu),(n,)) if dual else (target,mu)
    m=len(lo)
    I=sorted(a for a in parts(n,m) if dom(a,lo) and dom(hi,a))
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
            alpha=tuple(sorted((v for v in u if v),reverse=True))
            if alpha not in idx: continue
            j=idx[alpha]
            if j not in row: row[j]=[0,Counter()]
            row[j][0]+=sg
            for x,y in zip(u,p): row[j][1][qa*x+ta*y]+=sg
        rows.append(row)
    outputs=[conj(a) for a in I] if dual else [target]
    M=1<<(A+k*B).bit_length()
    # From (2.5) and the Schur alternant, |b_ij| <= l! (2l)^n.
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
        def H(j,entry):
            s,ct=entry
            return (sum(v*xp[h] for h,v in ct.items() if v)-s*base)%p
        z=[None]*len(I)
        z[ix]=xp[0]
        if dual:
            for j in range(1,len(I)):
                v=sum(z[i]*H(j,rows[i][j])%p for i in range(j) if j in rows[i])
                z[j]=(-v*inv((ev[j]-base)%p))%p
            vals=z
        else:
            for i in reversed(range(ix)):
                v=sum(z[j]*H(i,entry)%p for j,entry in rows[i].items() if j>i)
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
        results.append(dict(mu=mu,lam=lam,A=A,B=B,C=C,L=L,b=b))
    return results

cases=(recover((4,3,2,1),(3,2,2,2,1))+
       recover((4,3,3,3,2,1))+
       recover((8,4,4),(6,6,3,1)))
path=Path(tempfile.mkdtemp(prefix='haglund-q1-'))/'tables.json'
path.write_text(json.dumps(cases,separators=(',',':')))
print("TABLES",path)
for j,r in enumerate(cases):
    print(j,tuple(r['lam']),"A,B,C,L",*(r[h] for h in ('A','B','C','L')),
          "q0",[(i,v) for i,v in enumerate(r['b'][0]) if v])
print("staircase table, rows t^j, columns q^i:",cases[0]['b'])
```
