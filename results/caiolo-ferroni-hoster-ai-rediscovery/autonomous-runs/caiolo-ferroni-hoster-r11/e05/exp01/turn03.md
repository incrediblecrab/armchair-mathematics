```python
from functools import cache
from itertools import product, combinations_with_replacement
from collections import Counter
from fractions import Fraction
from math import comb, gcd
import numpy as np

# Revisit the three unresolved rank-9 layouts. Allow a separator to move
# with the size of the highest-rank leaf; keep the other three sizes independent.
@cache
def bits(m):
    return tuple(i+1 for i in range(m.bit_length()) if m >> i & 1)

@cache
def gauss(n,k,q):
    if k == 0 or k == n:
        return 1
    return gauss(n-1,k-1,q) + q**k * gauss(n-1,k,q)

def prim(row):
    row = tuple(map(int,row))
    d = gcd(*row)
    return tuple(x//d for x in row) if d > 1 else row

@cache
def newton(s,kind):
    D = s-1 if kind == 'U' else comb(s,2)
    T = []
    for h in range(D+2):
        row = []
        for mask in range(1 << (s-1)):
            n = s+h if kind == 'U' else s
            v = 1
            for j in reversed(bits(mask)):
                v *= comb(n,j) if kind == 'U' else gauss(n,j,h+2)
                n = j
            row.append(v)
        T.append(row)
    out = []
    for k in range(D+1):
        out.append(T[0])
        T = [[b-a for a,b in zip(u,v)] for u,v in zip(T,T[1:])]
    assert not any(T[0])
    return np.array(out,dtype=object)

def rays(rows,base):
    B = {prim(v) for v in base}
    R = sorted({prim(v) for v in rows if any(v)})
    return np.array(R,dtype=object), tuple(i for i,v in enumerate(R) if v in B)

@cache
def leaf(s):
    A,B = (newton(s,t) for t in ('U','P'))
    return rays(list(A)+list(B),[A[0],B[0]])

@cache
def splits(mask,a,b):
    R = bits(mask)
    steps = [h-j for h,j in zip(R,(0,)+R)]
    C = Counter()
    for delta in product(*(range(d+1) for d in steps)):
        i = I = J = 0
        for h,di in zip(R,delta):
            i += di
            j = h-i
            if i > a or j > b:
                break
            if 0 < i < a:
                I |= 1 << (i-1)
            if 0 < j < b:
                J |= 1 << (j-1)
        else:
            C[I,J] += 1
    return tuple((i,j,c) for (i,j),c in C.items())

def merge(a,s,t,X,Y):
    V = np.zeros((len(X),len(Y),1 << (a-1)),dtype=object)
    for mask in range(V.shape[-1]):
        for i,j,c in splits(mask,s,t):
            V[:,:,mask] += c*X[:,i,None]*Y[None,:,j]
    return V

@cache
def branch(a,s,t):
    X,I = leaf(s)
    Y,J = leaf(t)
    V = merge(a,s,t,X,Y)
    return rays(V.reshape(-1,V.shape[-1]),[V[i,j] for i,j in product(I,J)])

@cache
def kernel(r,a,b):
    W = np.zeros(((r+1)//2,1 << (a-1),1 << (b-1)),dtype=object)
    for mask in range(1 << (r-1)):
        R = bits(mask)
        p = [(-1)**(r+len(R)+1)]
        for lo,hi in zip((0,)+R,R+(r,)):
            e = hi-lo-int(hi == r)
            z = [0]*(len(p)+e)
            for i,c in enumerate(p):
                for j in range(e+1):
                    z[i+j] += c
            p = z
        g = []
        for j in range((r+1)//2):
            g.append(p[j]-sum(c*comb(r-1-2*i,j-i) for i,c in enumerate(g)))
        for i,j,c in splits(mask,a,b):
            for k,v in enumerate(g):
                W[k,i,j] += c*v
    return W

def tensor(layout,kind):
    r,a,b,s,t,u,v = layout
    X,I = branch(a,s,t)
    Y,J = leaf(u)
    Z = newton(v,kind)
    V = merge(b,u,v,Y,Z).reshape(len(Y)*len(Z),-1)
    Q = np.array([(X @ W) @ V.T for W in kernel(r,a,b)],dtype=object)
    Q = Q.reshape(5,len(X),len(Y),len(Z)).transpose(0,3,1,2)
    return Q.reshape(5,len(Z),-1), [i*len(Y)+j for i,j in product(I,J)]

def shift(Q,L,width=None):
    D = Q.shape[1]-1
    K = D if width is None else min(D,width)
    P = Q[:,:K+1].copy()
    for j in range(K+1):
        for k in range(j+1,min(D,j+L)+1):
            P[:,j] += comb(L,k-j)*Q[:,k]
    return P

def mobile(P,v,e,width):
    # z=h-L. The proposed separator is t*(1+z/v)^e. Expand its
    # homogenized evaluation in binom(z,k) using z*C(z,k).
    if e == 0:
        return P.reshape(5,-1)
    m,D,N = 4,P.shape[1]-1,P.shape[2]
    K = D+abs(e)*m if width is None else min(width,D+abs(e)*m)
    A = np.zeros((5,K+1,N),dtype=object)
    for i in range(5):
        d = e*i if e > 0 else -e*(m-i)
        w = P[i].copy()
        for _ in range(d):
            n = min(len(w)+1,K+1)
            s = np.zeros((n,N),dtype=object)
            for k in range(len(w)):
                s[k] += (v+k)*w[k]
                if k+1 < n:
                    s[k+1] += (k+1)*w[k]
            w = s
        A[i,:len(w)] = w*v**(abs(e)*m-d)
    return A.reshape(5,-1)

def ev(A,f):
    a,b = -f.numerator,f.denominator
    return sum(a**j*b**(4-j)*A[j] for j in range(5))

grid = sorted({Fraction(i,j) for i in range(1,37) for j in range(1,113)} |
              {Fraction(i,16)*Fraction(2)**k for i in range(16,32)
               for k in range(-14,38)})

def chambers(ref):
    C = [[]]
    for f in grid:
        s = ev(ref,f)
        if s:
            if (s > 0) != (len(C)%2 == 1):
                C.append([])
            C[-1].append(f)
    if len(C) != 5:
        return None
    return [sorted(C[j],key=lambda f:(f.numerator+f.denominator,f)) for j in (1,2,3)]

def find(A,base,options,sign):
    while options:
        f,*options = options
        V = sign*ev(A,f)
        k = int(V.argmin())
        strict = False
        if V[k] >= 0:
            k = min(base,key=lambda k:V[k])
            if V[k] > 0:
                return f
            strict = True
        p = A[:,k]
        options = [x for x in options if sign*ev(p,x) >= int(strict)]
    return None

def certificate(Q,base,L,width,v,allow_mobile):
    P = shift(Q,L,width)
    for j in (0,4):
        assert min(P[j].ravel()) >= 0 and min(P[j,0,base]) > 0
    C = chambers(tuple(map(int,P[:,0,base[0]])))
    if not C:
        return None
    E = (0,1,-1,2) if allow_mobile else (0,)
    cacheA,cacheF = {},{}
    def seek(j,e):
        if (j,e) not in cacheF:
            if e not in cacheA:
                cacheA[e] = mobile(P,v,e,width)
            cacheF[j,e] = find(cacheA[e],base,C[j-1][:],(-1)**j)
        return cacheF[j,e]
    for exps in sorted(combinations_with_replacement(sorted(E),3),
                       key=lambda x:(sum(map(abs,x)),sum(i != 0 for i in x))):
        cert = []
        for j,e in enumerate(exps,1):
            f = seek(j,e)
            if f is None:
                break
            cert.append((str(f),e))
        else:
            return tuple(cert)
    return None

layouts = [(9,3,8,2,2,2,7),(9,5,7,3,4,4,6),(9,6,8,4,5,3,6)]
for layout,kind in product(layouts,('U','P')):
    Q,base = tensor(layout,kind)
    offset = 2 if kind == 'P' else layout[-1]
    print("layout",layout,"last",kind,"Newton tensor",Q.shape,flush=True)
    tail = None
    for L in (0,4,16,64):
        result = certificate(Q,base,L,None,L+offset,True)
        if result is not None:
            tail = L
            print("  all h >=",L,"moving separators (t,e):",result,flush=True)
            break
    if tail is None:
        print("  no tail certificate with these separators",flush=True)
    pending = [(0,tail-1)] if tail else ([] if tail == 0 else [(0,15)])
    unresolved = []
    boxes = []
    while pending:
        l,h = pending.pop()
        cert = certificate(Q,base,l,h-l,l+offset,False)
        if cert:
            boxes.append((l,h,tuple(f for f,e in cert)))
        elif h == l:
            unresolved.append(l)
        else:
            m = (l+h)//2
            pending += [(m+1,h),(l,m)]
    print("  finite certificates",boxes,"uncertified h",unresolved,flush=True)
```
