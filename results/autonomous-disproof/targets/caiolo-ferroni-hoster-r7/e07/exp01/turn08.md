```python
from functools import cache
from math import comb, factorial, gcd
from time import monotonic
import ctypes as C
import ctypes.util
import numpy as np
import sympy as sp

# Last two triples: (a,b,R)=(7,7,13),(7,7,14).
# Remove the leading-coefficient square from the Bezout determinant before
# interpolation. The resulting 5-by-5 determinant has parameter degree 10
# in the sextic coefficients, instead of 12.
@cache
def gb(n,k,z):
    if k==0 or k==n: return 1
    return gb(n-1,k-1,z)+z**k*gb(n-1,k,z)

@cache
def span(v,k,s):
    if k<v: return 0
    N=(s**v-1)//(s-1)
    if k>N: return 0
    return comb(N,k)-sum(gb(v,w,s)*span(w,k,s) for w in range(v))

@cache
def eligible(b,k,c,s):
    return sum(gb(b,v,s)*span(v,k,s)
               for v in range(max(0,k-c+1),min(k,b)+1))

@cache
def seg(n):
    return tuple((-1)**i*comb(n-i,i) for i in range(n//2+1))

def merge(rows,n,chow=False):
    out=[0]*((n-int(chow))//2+1)
    for j in range(n):
        g=n-j
        for v,c in enumerate(seg(g-int(chow))):
            w=c if g%2 else -c
            for u,z in enumerate(rows[j]): out[u+v]=out[u+v]+w*z
    return tuple(out)

@cache
def prodF(i,k,q):
    n=i+k
    if not n: return (1,)
    rows=[[0]*(j//2+1) for j in range(n)]
    for h in range(i+1):
        for l in range(k+1):
            if h+l==n: continue
            w=gb(i,h,q)*comb(k,l)
            for u,z in enumerate(prodF(h,l,q)): rows[h+l][u]+=w*z
    return merge(rows,n)

def powers(V):
    N=[]
    for i in range(V.shape[0]):
        if not V.any(): break
        f=factorial(i)
        assert not (V[0]%f).any()
        N.append(V[0]//f)
        V=V[1:]-V[:-1]
    if not N: return np.zeros((1,V.shape[1]),dtype=object)
    P=np.zeros((len(N),len(N[0])),dtype=object)
    P[0]=N[-1]
    for i in range(len(N)-2,-1,-1):
        h=len(N)-1-i
        P[1:h+1]=P[:h]-i*P[1:h+1]
        P[0]=N[i]-i*P[0]
    return P

def coefficients(a,b,Rmax):
    qs=range(2,3+comb(a,2))
    ss=range(2,3+(Rmax-1)*(b-1))
    first={}
    for i in range(a):
        for k in range(Rmax-i):
            first[i,k]=tuple(np.array([gb(a,i,q)*prodF(i,k,q)[u] for q in qs],
                                      dtype=object)[:,None] for u in range((i+k)//2+1))
    upper={}
    def rows(j,n):
        out=[[0]*(h//2+1) for h in range(n)]
        for (i,k),co in first.items():
            if i+k>=n: continue
            w=np.array([eligible(j,k,a-i,s) for s in ss],dtype=object)
            if w.any():
                for u,v in enumerate(co): out[i+k][u]=out[i+k][u]+v*w
        for h in range(min(j,max(0,n-a))):
            w=np.array([gb(j,h,s) for s in ss],dtype=object)
            for u,v in enumerate(upper[h]): out[a+h][u]=out[a+h][u]+v*w
        return out
    for j in range(min(b,max(0,Rmax-a))):
        upper[j]=merge(rows(j,a+j),a+j)
    below=rows(b,Rmax)
    for R in (13,14):
        G=merge(below,R,True)
        P=[powers(powers(factorial(R-1)*g).T).T for g in G]
        h=gcd(*(gcd(*p.flat) for p in P))
        yield R,[p//h for p in P],tuple(int(g[0,0]) for g in G)

try:
    from gmpy2 import mpz as Z
except ImportError:
    lib=C.CDLL(ctypes.util.find_library("gmp"))
    class MP(C.Structure):
        _fields_=[("alloc",C.c_int),("size",C.c_int),("limbs",C.c_void_p)]
    ptr=C.POINTER(MP)
    def fn(name,args,result=None):
        f=getattr(lib,"__gmpz_"+name)
        f.argtypes=args
        f.restype=result
        return f
    init=fn("init",[ptr]); clear=fn("clear",[ptr]); small=fn("set_si",[ptr,C.c_long])
    imp=fn("import",[ptr,C.c_size_t,C.c_int,C.c_size_t,C.c_int,C.c_size_t,C.c_void_p])
    exp=fn("export",[C.c_void_p,C.POINTER(C.c_size_t),C.c_int,C.c_size_t,C.c_int,C.c_size_t,ptr],C.c_void_p)
    bits=fn("sizeinbase",[ptr,C.c_int],C.c_size_t)
    neg=fn("neg",[ptr,ptr]); plus=fn("add",[ptr,ptr,ptr]); minus=fn("sub",[ptr,ptr,ptr])
    times=fn("mul",[ptr,ptr,ptr]); times_si=fn("mul_si",[ptr,ptr,C.c_long])
    div=fn("divexact",[ptr,ptr,ptr])
    class Z:
        __slots__=("z",)
        def __init__(self,x=0):
            self.z=MP(); init(self.z)
            if -(1<<62)<x<(1<<62): small(self.z,x)
            else:
                bs=abs(x).to_bytes((abs(x).bit_length()+7)//8,"little")
                imp(self.z,len(bs),-1,1,0,0,bs)
                if x<0: neg(self.z,self.z)
        def __del__(self): clear(self.z)
        def __int__(self):
            b=C.create_string_buffer((bits(self.z,2)+7)//8)
            exp(b,None,-1,1,0,0,self.z)
            x=int.from_bytes(b.raw,"little")
            return -x if self.z.size<0 else x
        def __bool__(self): return self.z.size!=0
        def __add__(self,y):
            r=Z(); plus(r.z,self.z,y.z); return r
        def __sub__(self,y):
            r=Z(); minus(r.z,self.z,y.z); return r
        def __mul__(self,y):
            r=Z()
            if isinstance(y,int): times_si(r.z,self.z,y)
            else: times(r.z,self.z,y.z)
            return r
        def __floordiv__(self,y):
            r=Z(); div(r.z,self.z,y.z); return r

def disc_scaled(coeff):
    p=list(map(Z,coeff)); m=len(p)-1; n=m-1
    d=[p[i+1]*(i+1) for i in range(m)]+[Z(0)]
    M=[[Z(0) for _ in range(n)] for _ in range(n)]
    for i in range(1,m+1):
        for j in range(i):
            z=p[i]*d[j]-p[j]*d[i]
            for l in range((i-j)//2,i-j):
                h,k=i-1-l,j+l
                if k<n: M[h][k]=M[h][k]+z
    # In Bez(p,p'), last column above diagonal is p_m d and last entry
    # is m p_m^2. The Schur complement gives det(Mnew)=m^(m-2) disc(p).
    for i in range(n):
        for j in range(i,n):
            M[i][j]=M[i][j]*m-d[i]*d[j]
    prev=Z(1)
    for h in range(n-1):
        pivot=M[h][h]
        assert pivot
        for i in range(h+1,n):
            for j in range(i,n):
                z=M[i][j]*pivot-M[h][i]*M[h][j]
                M[i][j]=z if h==0 else z//prev
        prev=pivot
    return int(M[-1][-1])

def certify(P,anchor):
    m=len(P)-1; n=m-1
    x=sp.Symbol("x")
    f=sp.Poly.from_list(list(reversed(anchor)),x)
    disc=int(f.discriminant())
    assert disc_scaled(anchor)==disc*m**(m-2)
    assert f.sqf_part().count_roots(-sp.oo,0)==m
    edges=tuple((int(np.count_nonzero(p<0)),int(p[0,0]>0)) for p in (P[0],P[-1]))
    U=2*n*max(p.shape[0]-1 for p in P)
    V=2*n*max(p.shape[1]-1 for p in P)
    T=sum(sum(sum(abs(c) for c in row)*U**i for i,row in enumerate(p)) for p in P)
    # Uniform l1 bound on every shifted-s polynomial after up to U differences.
    bound=(factorial(n)*(3*m*m*T*T)**n)<<U
    shift=8*((bound.bit_length()+10)//8+1)
    base=1<<shift; mask=base-1
    signmask=((1<<((V+1)*shift))-1)//mask << (shift-1)
    packed=[[sum(int(c)<<(shift*j) for j,c in enumerate(row) if c)
             for row in p] for p in P]
    def at(p,u):
        y=0
        for c in reversed(p): y=y*u+c
        return y
    vals=[disc_scaled([at(p,u) for p in packed]) for u in range(U+1)]
    axis=powers(np.array([(v+base//2)%base-base//2 for v in vals],dtype=object)[:,None])[:,0]
    assert axis[0]>0
    bad=positive=0
    bytewidth=shift//8
    for _ in range(U+1):
        z=vals[0]
        if z<0 or z&signmask: bad+=1
        elif z:
            bs=z.to_bytes((V+1)*bytewidth,"little")
            positive+=sum(any(bs[k:k+bytewidth]) for k in range(0,len(bs),bytewidth))
        vals=[v-u for u,v in zip(vals,vals[1:])]
    return (U,V,positive,bad,all(z>=0 for z in axis),len(axis)-1,edges,disc)

clock=monotonic()
for R,P,anchor in coefficients(7,7,14):
    print("(7,7,R)",R,"anchor gamma",anchor,flush=True)
    res=certify(P,anchor)
    print("U,V,positive mixed coefficients,bad rows,nonnegative edge,edge degree,"
          "constant/leading (negative powers,positive anchor),unscaled anchor discriminant",
          res,"elapsed",round(monotonic()-clock,1),flush=True)
```
