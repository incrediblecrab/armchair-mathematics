```python
from itertools import product
from math import comb, factorial, gcd, prod
from functools import reduce
from fractions import Fraction
import numpy as np

# Index flag counts by compositions of total rank <= 6.
C = [tuple(b-a for a,b in zip([0]+r,r))
     for mask in range(64)
     for r in [[j+1 for j in range(6) if mask & (1<<j)]]]
idx = {c:i for i,c in enumerate(C)}
splits = [[(idx[tuple(j for j in u if j)],
            idx[tuple(i-j for i,j in zip(c,u) if i!=j)])
           for u in product(*(range(i+1) for i in c))] for c in C]
unit = [1]+[0]*63
def mul(A,B):
    return [sum(A[i]*B[j] for i,j in pairs) for pairs in splits]
def leaf(h,n):
    out = []
    for c in C:
        r = w = 0
        v = 1
        for j in c:
            r = w+j
            if r>h:
                v=0
                break
            if r<h:
                v *= comb(n-w,j)
            w=r
        out.append(v)
    return out
def cap(A,h):
    return [v if sum(c)<h else A[idx[c[:-1]]] if sum(c)==h else 0
            for c,v in zip(C,A)]
def power(A,k):
    plus=A.copy()
    plus[0]-=1
    v=unit
    ans=unit.copy()
    for i in range(1,min(6,k)+1):
        v=mul(v,plus)
        b=comb(k,i)
        ans=[s+b*t for s,t in zip(ans,v)]
    return ans
def gamma(f):
    b=list(f)
    for i in range(6):
        for m in range(64):
            if m & (1<<i):
                b[m]-=b[m^(1<<i)]
    g=[0]*4
    for s in range(32):
        if not (s & (s<<1)):
            g[s.bit_count()]+=b[63^s]
    return tuple(g)
def two(m,n):
    return gamma(mul(leaf(3,m),leaf(5,n)))
def four(a,b,c,d):
    L=cap(mul(leaf(3,a),leaf(2,b)),4)
    R=cap(mul(leaf(3,c),leaf(3,d)),5)
    return gamma(mul(L,R))
from functools import lru_cache
@lru_cache(None)
def cluster(m,n):
    return cap(power(leaf(2,n),m),4)
def repeated(k,m,n):
    return gamma(power(cluster(m,n),k))
def disc(g):
    a,b,c,d=g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def interpolate(fun,base,ds):
    shape=tuple(i+1 for i in ds)
    A=np.empty(shape+(4,),dtype=object)
    for ix in np.ndindex(shape):
        A[ix]=fun(*(u+v for u,v in zip(base,ix)))
    D=1
    for axis,d in enumerate(ds):
        # d! times the map from values at 0,...,d to monomial coefficients
        Q=np.zeros((d+1,d+1),dtype=object)
        for j in range(d+1):
            v=[(-1)**(d-j)*comb(d,j)]
            for h in range(d+1):
                if h!=j:
                    v=[a-h*b for a,b in zip([0]+v,v+[0])]
            Q[:,j]=v
        A=np.moveaxis(np.tensordot(Q,A,axes=(1,axis)),0,axis)
        D*=factorial(d)
    f=reduce(gcd,(int(w) for w in A.flat),D)
    return A//f,D//f

def ev(A,pt):
    V=[0]*4
    for ix in np.ndindex(A.shape[:-1]):
        t=prod(x**j for x,j in zip(pt,ix))
        V=[a+t*int(b) for a,b in zip(V,A[ix])]
    return tuple(V)

def discstats(A):
    # Kronecker substitution with disjoint exponent boxes; bias each
    # coefficient digit so decoding works for either sign without carries.
    ds=[n-1 for n in A.shape[:-1]]
    shape=[4*d+1 for d in ds]
    L=prod(shape)
    M=max(sum(abs(int(x)) for x in A[...,i].flat) for i in range(4))
    width=((108*M**4).bit_length()+7)//8
    stride=[prod(shape[:i]) for i in range(len(ds))]
    V=[0]*4
    for ix in np.ndindex(A.shape[:-1]):
        shift=8*width*sum(a*b for a,b in zip(ix,stride))
        for j in range(4):
            V[j]+=int(A[ix+(j,)])<<shift
    B=1<<(8*width-1)
    bias=int.from_bytes((bytes(width-1)+b'\x80')*L,'little')
    raw=(disc(V)+bias).to_bytes(width*L,'little')
    vals=[int.from_bytes(raw[i:i+width],'little')-B
          for i in range(0,len(raw),width)]
    assert vals[0]==disc(A[(0,)*len(ds)].tolist())
    nz=[v for v in vals if v]
    return (len(nz),sum(v<0 for v in nz),min(nz),vals[0],vals[-1])

assert two(4,6)==(60,4821,24013,7515)
assert four(3,2,3,3)==(190,15107,73791,22630)
assert repeated(2,2,2)==gamma(leaf(7,8))
for name,fun,base,ds in [
    ('two',two,(4,6),(2,4)), ('four',four,(3,2,3,3),(2,1,2,2)),
    ('repeated',repeated,(2,2,2),(6,6,6))]:
    A,D=interpolate(fun,base,ds)
    for pt in [tuple(9+i for i in range(len(base))), tuple(12-i for i in range(len(base)))]:
        assert ev(A,pt)==tuple(D*w for w in fun(*(a+b for a,b in zip(base,pt))))
    g=fun(*base)
    print(name,'base',base,'gamma',g,'disc',disc(g),'reduced scale',D,flush=True)
    print('disc: (#nonzero,#negative,min nonzero,constant,full corner)',discstats(A),flush=True)
    for q in [Fraction(-1),Fraction(-1,4),Fraction(-1,8),Fraction(-1,16),Fraction(0)]:
        p,s=q.numerator,q.denominator
        B=sum(A[...,i]*(p**i*s**(3-i)) for i in range(4))
        v=[int(x) for x in B.flat if x]
        print('q',str(q),'#nonzero,min,max,constant',len(v),min(v),max(v),int(B.flat[0]))
    b=[int(x) for x in A[...,3].flat if x]
    print('cubic leading coefficient: #nonzero,min,max,constant',len(b),min(b),max(b),int(A[...,3].flat[0]),flush=True)
```
