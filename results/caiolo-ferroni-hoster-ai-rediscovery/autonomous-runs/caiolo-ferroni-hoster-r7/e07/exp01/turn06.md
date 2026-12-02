```python
from functools import cache
from itertools import product
from math import comb, factorial, gcd
from time import monotonic
import ctypes as C
import ctypes.util
import numpy as np
import sympy as sp

# Certify higher ranks by continuing the roots along s=2, then up each
# integer-q vertical line. Only one discriminant per dimension/rank is needed.
try:
    from gmpy2 import mpz as Z
    backend = "gmpy2"
except ImportError:
    lib = C.CDLL(ctypes.util.find_library("gmp"))
    class MP(C.Structure):
        _fields_ = [("alloc",C.c_int),("size",C.c_int),("limbs",C.c_void_p)]
    ptr = C.POINTER(MP)
    def fn(name, args, result=None):
        f=getattr(lib,"__gmpz_"+name)
        f.argtypes=args
        f.restype=result
        return f
    init=fn("init",[ptr]); clear=fn("clear",[ptr])
    set_si=fn("set_si",[ptr,C.c_long])
    imp=fn("import",[ptr,C.c_size_t,C.c_int,C.c_size_t,C.c_int,C.c_size_t,C.c_void_p])
    exp=fn("export",[C.c_void_p,C.POINTER(C.c_size_t),C.c_int,C.c_size_t,C.c_int,C.c_size_t,ptr],C.c_void_p)
    bits=fn("sizeinbase",[ptr,C.c_int],C.c_size_t)
    neg=fn("neg",[ptr,ptr]); plus=fn("add",[ptr,ptr,ptr])
    minus=fn("sub",[ptr,ptr,ptr]); times=fn("mul",[ptr,ptr,ptr])
    times_si=fn("mul_si",[ptr,ptr,C.c_long]); div=fn("divexact",[ptr,ptr,ptr])
    class Z:
        __slots__=("z",)
        def __init__(self,x=0):
            self.z=MP()
            init(self.z)
            if -(1<<62)<x<(1<<62): set_si(self.z,x)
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
    backend="libgmp"
assert int((Z(-(1<<700)+1)*Z(33))//Z(3))==11*(-(1<<700)+1)
print("exact integer backend",backend,flush=True)

@cache
def gb(n,k,q):
    if not 0<=k<=n: return 0
    if k==0 or k==n: return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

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

def power_axis(V):
    new=[]
    for i in range(V.shape[0]):
        if not V.any(): break
        f=factorial(i)
        assert not (V[0]%f).any()
        new.append(V[0]//f)
        V=V[1:]-V[:-1]
    if not new: return np.zeros((1,V.shape[1]),dtype=object)
    n=len(new)
    P=np.zeros((n,len(new[0])),dtype=object)
    P[0]=new[-1]
    for i in range(n-2,-1,-1):
        h=n-1-i
        P[1:h+1]=P[:h]-i*P[1:h+1]
        P[0]=new[i]-i*P[0]
    return P

def gamma_powers(a,b,R):
    dq=comb(a,2); ds=(R-1)*(b-1)
    qs=range(2,3+dq); ss=range(2,3+ds)
    A={}
    for i in range(min(R,a)):
        for k in range(R-i):
            A[i,k]=tuple(np.array([gb(a,i,q)*prodF(i,k,q)[u] for q in qs],
                                      dtype=object)[:,None] for u in range((i+k)//2+1))
    special={}
    def rows(j,n):
        out=[[0]*(h//2+1) for h in range(n)]
        for (i,k),left in A.items():
            if i+k>=n: continue
            w=np.array([eligible(j,k,a-i,s) for s in ss],dtype=object)
            if w.any():
                for u,z in enumerate(left): out[i+k][u]=out[i+k][u]+z*w
        for h in range(min(j,max(0,n-a))):
            w=np.array([gb(j,h,s) for s in ss],dtype=object)
            for u,z in enumerate(special[h]): out[a+h][u]=out[a+h][u]+z*w
        return out
    for j in range(min(b,max(0,R-a))):
        special[j]=merge(rows(j,a+j),a+j)
    G=merge(rows(b,R),R,True)
    P=[power_axis(power_axis(factorial(R-1)*g).T).T for g in G]
    h=gcd(*(gcd(*p.flat) for p in P))
    return [p//h for p in P],tuple(int(g[0,0]) for g in G)

def bezdet(coeff):
    p=list(map(Z,coeff))
    m=len(p)-1
    d=[p[i+1]*(i+1) for i in range(m)]+[Z(0)]
    M=[[Z(0) for _ in range(m)] for _ in range(m)]
    for i in range(1,m+1):
        for j in range(i):
            z=p[i]*d[j]-p[j]*d[i]
            for l in range(i-j):
                h,k=i-1-l,j+l
                if h<=k: M[h][k]=M[h][k]+z
    prev=Z(1)
    for h in range(m-1):
        pivot=M[h][h]
        assert pivot
        for i in range(h+1,m):
            for j in range(i,m):
                z=M[i][j]*pivot-M[h][i]*M[h][j]
                M[i][j]=z if h==0 else z//prev
        prev=pivot
    return int(M[-1][-1])

def run(a,b,R):
    P,anchor=gamma_powers(a,b,R)
    m=len(P)-1
    x=sp.Symbol("x")
    poly=sp.Poly.from_list(list(reversed(anchor)),x)
    assert poly.sqf_part().count_roots(-sp.oo,0)==m
    assert bezdet(anchor)==int(poly.discriminant())*anchor[-1]**2
    # Degree bounds for det Bez(G,G') and a common absolute coefficient bound
    # after up to Dq differences. BASE exceeds four times that bound.
    Dq=2*m*max(p.shape[0]-1 for p in P)
    Ds=2*m*max(p.shape[1]-1 for p in P)
    T=sum(sum(sum(abs(c) for c in row)*Dq**i for i,row in enumerate(p)) for p in P)
    bound=(factorial(m)*(2*m*T*T)**m)<<Dq
    shift=8*((bound.bit_length()+10)//8+1)
    base=1<<shift
    mask=base-1
    signmask=((1<<((Ds+1)*shift))-1)//mask << (shift-1)
    packed=[[sum(int(c)<<(shift*j) for j,c in enumerate(row) if c)
             for row in p] for p in P]
    def at(p,u):
        y=0
        for c in reversed(p): y=y*u+c
        return y
    vals=[bezdet([at(p,u) for p in packed]) for u in range(Dq+1)]
    axis=[(v+base//2)%base-base//2 for v in vals]
    axis=power_axis(np.array(axis,dtype=object)[:,None])[:,0]
    axisok=bool(min(axis)>=0 and axis[0]>0)
    good=positive=0
    anchorok=vals[0]>0 and (vals[0]&mask)>0
    for i in range(Dq+1):
        z=vals[0]
        if z>=0 and not (z&signmask):
            good+=1
            if z:
                buf=z.to_bytes((Ds+1)*(shift//8),"little")
                size=shift//8
                positive+=sum(any(buf[j:j+size]) for j in range(0,len(buf),size))
        vals=[v-u for u,v in zip(vals,vals[1:])]
    return (good==Dq+1 and axisok and anchorok,Dq,Ds,good,positive,
            len(axis)-1,axisok,int(poly.discriminant()))

clock=monotonic()
dims=sorted(((a,b,R) for a,b in product(range(2,8),repeat=2)
             for R in range(11,a+b+1)),key=lambda t:(t[2],t[0]*t[1],t[0]))
print("target dimension/rank triples",len(dims),flush=True)
for a,b,R in dims:
    res=run(a,b,R)
    print((a,b,R),"certified,Dq,Ds,good rows,positive mixed coefficients,"
          "edge degree,edge positive,unscaled anchor disc",res,
          "elapsed",round(monotonic()-clock,1),flush=True)
    if monotonic()-clock>205: break
```
