```python
from collections import Counter
from functools import cache
from itertools import accumulate
from math import factorial, prod
from hashlib import sha256
import json
import numpy as np
from sympy import isprime, primitive_root

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((i,) + a for i in range(min(n, cap), 0, -1)
                 for a in parts(n-i, i))

def dom(a, b):
    return all(sum(a[:i]) >= sum(b[:i]) for i in range(1, max(len(a),len(b))+1))

@cache
def chi(a, rho):
    if not rho:
        return int(not a)
    m = len(a)
    beta = tuple(x+m-1-i for i,x in enumerate(a))
    r = rho[0]
    ans = 0
    for j,x in enumerate(beta):
        y = x-r
        if y < 0 or y in beta:
            continue
        v = sorted(beta[:j]+beta[j+1:]+(y,), reverse=True)
        nu = tuple(z for i,t in enumerate(v) if (z := t-m+1+i))
        ans += (-1)**sum(y<t<x for t in beta) * chi(nu,rho[1:])
    return ans

def inv(v,p):
    if np.any(v == 0):
        raise ZeroDivisionError
    e, out = p-2, np.ones_like(v)
    while e:
        if e&1:
            out = out*v%p
        v = v*v%p
        e //= 2
    return out

def gram_tables(mu, targets=None, upper=False):
    n = sum(mu)
    cells = [(s-j,1+sum(t>=j for t in mu[i+1:]))
             for i,s in enumerate(mu) for j in range(1,s+1)]
    A,B = map(sum,zip(*cells))
    k = A+1
    R = parts(n,n)
    # Lower Schur Gram from (2.1); for the wide pair its inverse gives
    # a smaller system on the upper dominance ideal.
    I = ([a for a in R if dom(a,mu)] if upper else
         [a for a in reversed(R) if dom(mu,a)])
    assert I[-1] == mu
    targets = list(I) if targets is None else targets
    S = I+targets if upper else I
    s = len(I)
    X = np.array([[chi(a,r) for r in R] for a in S], dtype=np.int64)
    Z = [prod(i**m*factorial(m) for i,m in Counter(r).items()) for r in R]
    fact = factorial(n)
    # Check ordinary character orthogonality over Z, not just modulo p.
    Xobj = X.astype(object)
    hall = (Xobj*np.array([fact//z for z in Z], dtype=object))@Xobj.T
    assert np.array_equal(hall, fact*np.eye(len(S),dtype=object))
    ii,jj = np.triu_indices(len(S))
    pair = X[ii]*X[jj]
    M = 1 << (A+k*B).bit_length()
    rev = np.array([int(f'{i:0{M.bit_length()-1}b}'[::-1],2) for i in range(M)])
    bound = max(factorial(len(l))*(2*len(l))**n for l in targets)
    modulus, trial = 1, (2**26)//M
    CRT = [[0]*M for _ in targets]
    while modulus <= 2*bound:
        trial += 1
        p = M*trial+1
        if not isprime(p):
            continue
        assert len(R)*(p-1)**2 < 2**63
        g = int(primitive_root(p))
        root = pow(g,(p-1)//M,p)
        roots = np.array([pow(root,i,p) for i in range(M)],dtype=np.int64)
        for shift in range(1,100):
            c = pow(g,shift,p)
            x = c*roots%p
            xp = [np.ones(M,dtype=np.int64)]
            for h in range(max(k*n,max(u+k*v for u,v in cells))):
                xp.append(xp[-1]*x%p)
            try:
                w = [None]
                for h in range(1,n+1):
                    f,t = (1-xp[h])%p, (1-xp[k*h])%p
                    w.append(t*inv(f,p)%p if upper else f*inv(t,p)%p)
                weights = []
                for r,z in zip(R,Z):
                    v = xp[0]*pow(z,-1,p)
                    for h in r:
                        v = v*w[h]%p
                    weights.append(v)
                W = np.ascontiguousarray(np.array(weights).T)
                tri = ((pair%p)@W.T)%p
                H = np.empty((len(S),len(S),M),dtype=np.int64)
                H[ii,jj] = tri
                H[jj,ii] = tri
                H = H[:,:s]
                diag = []
                for i in range(s-1):
                    ri = inv(H[i,i],p)
                    diag.append(ri)
                    mult = H[i+1:,i]*ri%p
                    H[i+1:,i+1:] = (H[i+1:,i+1:]-mult[:,None,:]*H[i,i+1:])%p
                if upper:
                    vals = H[s:,s-1]*inv(H[s-1,s-1],p)%p
                else:
                    v = np.empty((s,M),dtype=np.int64)
                    v[-1] = 1
                    for i in reversed(range(s-1)):
                        v[i] = -(np.sum(H[i,i+1:]*v[i+1:]%p,axis=0)%p)*diag[i]%p
                    vals = v[[I.index(a) for a in targets]]
                break
            except ZeroDivisionError:
                continue
        else:
            raise ArithmeticError("no regular Gram coset")
        cell = xp[0].copy()
        for u,v in cells:
            cell = cell*(1-xp[u+k*v])%p
        Y = (vals*cell%p)[:,rev].copy()
        size = 2
        while size <= M:
            half = size//2
            V = Y.reshape(len(targets),-1,size)
            left = V[:,:,:half].copy()
            right = V[:,:,half:]*roots[(-np.arange(half)*(M//size))%M]%p
            V[:,:,:half],V[:,:,half:] = (left+right)%p,(left-right)%p
            size *= 2
        Y = Y*np.array([pow(M,-1,p)*pow(c,-i,p)%p for i in range(M)],dtype=np.int64)%p
        mi = pow(modulus,-1,p)
        for j in range(len(targets)):
            CRT[j] = [a+modulus*((mi*(int(h)-a))%p) for a,h in zip(CRT[j],Y[j])]
        modulus *= p
    tables = {}
    for lam,coeff in zip(targets,CRT):
        coeff = [v if 2*v<=modulus else v-modulus for v in coeff]
        assert max(map(abs,coeff))<=bound and not any(coeff[A+k*B+1:])
        b = [coeff[j*k:(j+1)*k] for j in range(B+1)]
        assert all(b[j][i]==(-1)**n*b[B-j][A-i] for j in range(B+1) for i in range(k))
        p1 = [1]
        for _,v in cells:
            t = p1+[0]*v
            for j,h in enumerate(p1):
                t[j+v] -= h
            p1 = t
        assert [sum(row) for row in b] == [sum(b[0])*h for h in p1]
        assert min(b[0])>=0
        tables[lam] = b
    print("Gram",mu,"ideal",s,"inverse" if upper else "ordinary","outputs",len(tables),
          "CRT bits",modulus.bit_length(),flush=True)
    return tables

def scalar(b,k,n):
    A,B = len(b[0])-1,len(b)-1
    v = [0]*(A+B*k+1)
    for j,row in enumerate(b):
        for i,c in enumerate(row):
            v[j*k+i] += c
    for _ in range(n):
        v = list(accumulate(v))
    assert not any(v[-n:])
    v = v[:-n]
    assert v == v[::-1]
    return v

def dif(v):
    while v:
        yield v[0]
        v = [y-x for x,y in zip(v,v[1:])]

def audit(mu,tables,skip):
    stats = [[0,0,0] for _ in range(3)]
    def count(j,x):
        stats[j][(x>0)-(x<0)+1] += 1
    n = sum(mu)
    for lam,b in sorted(tables.items()):
        A,B = len(b[0])-1,len(b)-1
        for k in range(1,A+1):
            if k not in skip:
                for x in scalar(b,k,n):
                    count(0,x)
        v = [scalar(b,A+1+h,n) for h in range(n)]
        for j in range(B//2+1):
            for u in range(A):
                for val in dif([row[j*(A+1+h)+u] for h,row in enumerate(v)]):
                    count(1,val)
            V = [list(dif([v[x+y][j*(A+1+x+y)+A+x] for y in range(n-x)]))
                 for x in range(n)]
            for t in range(n):
                for val in dif([V[x][t] for x in range(n-t)]):
                    count(2,val)
    obj = [[list(l),b] for l,b in sorted(tables.items())]
    print("audit",mu,stats,"sha256",sha256(json.dumps(obj,separators=(',',':')).encode()).hexdigest(),
          flush=True)

for mu,targets,upper,skip in [
    ((4,3,2,1),[(3,2,2,2,1)],False,set()),
    ((4,3,3,3,2,1),None,False,{3,4}),
    ((8,4,4),[(6,6,3,1)],True,{2})]:
    audit(mu,gram_tables(mu,targets,upper),skip)
```
