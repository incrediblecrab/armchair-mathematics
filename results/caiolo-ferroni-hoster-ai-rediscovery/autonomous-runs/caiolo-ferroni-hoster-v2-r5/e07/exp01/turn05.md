```python
from functools import cache
from math import comb, factorial, gcd
from time import monotonic
from ctypes import (CDLL, Structure, c_int, c_void_p, c_size_t, c_ulong,
                    POINTER, byref, create_string_buffer)
from ctypes.util import find_library

# Certify whole field-order quadrants, not just rays. Use a single exact
# integer discriminant to recover all coefficients of a bivariate one.
@cache
def Q(n,k,q):
    if k==0 or k==n: return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)

@cache
def span(j,k,s,bound):
    if k<j: return 0
    N=(s**j-1)//(s-1)
    if not N: return int(k==0)
    if bound:
        return comb(N+k-1,k)+sum(Q(j,h,s)*span(h,k,s,True) for h in range(j))
    if k>N: return 0
    return comb(N,k)-sum(Q(j,h,s)*span(h,k,s,False) for h in range(j))

@cache
def adm(j,k,e,s,bound):
    return sum(Q(j,h,s)*span(h,k,s,bound)
               for h in range(max(0,k-e+1),min(k,j)+1))

@cache
def L(d,bound):
    return tuple((1 if bound else (-1)**i)*comb(d-i,i) for i in range(d//2+1))

def rows(n):
    return [[0]*(i//2+1) for i in range(n)]

def add(p,v,c):
    for i,x in enumerate(v): p[i]+=c*x

def finish(R,dual,bound):
    n=len(R)
    g=[0]*((n-dual)//2+1)
    for h,p in enumerate(R):
        d=n-h
        for j,c in enumerate(L(d-dual,bound)):
            z=c if bound or d%2 else -c
            for i,v in enumerate(p): g[i+j]+=z*v
    return tuple(g)

@cache
def lower(f,k,q,bound):
    if not f+k: return (1,)
    R=rows(f+k)
    for p in range(f+1):
        for h in range(k+1):
            if (p,h)!=(f,k):
                add(R[p+h],lower(p,h,q,bound),Q(f,p,q)*comb(k,h))
    return finish(R,0,bound)

def gamma(a,b,q,s,bound=False):
    U=[]
    for j in range(b+1):
        R=rows(a+j)
        for f in range(a):
            cf=Q(a,f,q)
            for k in range(a+j-f):
                m=adm(j,k,a-f,s,bound)
                if m: add(R[f+k],lower(f,k,q,bound),cf*m)
        for h,p in enumerate(U): add(R[a+h],p,Q(j,h,s))
        U.append(finish(R,int(j==b),bound))
    return U[-1]

def interpolate(c):
    A=[]
    while c:
        v,rem=divmod(c[0],factorial(len(A)))
        assert not rem
        A.append(v)
        c=[y-x for x,y in zip(c,c[1:])]
    z=[]
    for j in reversed(range(len(A))):
        z=([A[j]-j*z[0]]+[x-j*y for x,y in zip(z,z[1:])]+[z[-1]]
           if z else [A[j]])
    return z

def table(a,b):
    # X=q-2, Y=s-2. At q=s=3 the "bound" recursion majorizes
    # coefficient l1 norms in X,Y: Q is positive, and
    # ||binom(N,k)||_1 <= binom(N(3)+k-1,k). There is at most one
    # spanning-subset factor per summand, so (r-1)! clears denominators.
    K=factorial(a+b-1)
    limits=gamma(a,b,3,3,True)
    bits=(2*K*max(limits)).bit_length()+1
    base=1<<bits
    D=comb(a,2)
    sample=[gamma(a,b,2+x,2+base) for x in range(D+1)]
    H=[]
    for i,col in enumerate(zip(*sample)):
        T={}
        for p,w in enumerate(interpolate([K*v for v in col])):
            h=0
            while w:
                c=w%(base)
                if c>=base//2: c-=base
                if c: T[p,h]=c
                w=(w-c)//base
                h+=1
        assert sum(map(abs,T.values()))<=K*limits[i]
        H.append(T)
    common=gcd(*(c for T in H for c in T.values()))
    H=[{k:v//common for k,v in T.items()} for T in H]
    assert [common*sum(c*3**p*4**h for (p,h),c in T.items()) for T in H]==[
        K*v for v in gamma(a,b,5,6)]
    span.cache_clear()
    adm.cache_clear()
    return H

libname=find_library('gmp')
print("native integer arithmetic available",bool(libname),flush=True)
if not libname:
    raise SystemExit("No GMP; skipping the large packed determinants.")

lib=CDLL(libname)
class MP(Structure):
    _fields_=[("alloc",c_int),("size",c_int),("limbs",c_void_p)]
P=POINTER(MP)
def bind(name,args,result=None):
    f=getattr(lib,"__gmpz_"+name)
    f.argtypes=args
    f.restype=result
    return f
init=bind("init",[P])
clear=bind("clear",[P])
imp=bind("import",[P,c_size_t,c_int,c_size_t,c_int,c_size_t,c_void_p])
exp=bind("export",[c_void_p,POINTER(c_size_t),c_int,c_size_t,c_int,c_size_t,P],c_void_p)
mul=bind("mul",[P,P,P])
sub=bind("sub",[P,P,P])
neg=bind("neg",[P,P])
ui=bind("mul_ui",[P,P,c_ulong])
divexact=bind("divexact",[P,P,P])
siz=bind("sizeinbase",[P,c_int],c_size_t)
class Z:
    __slots__=("v","ptr")
    def __init__(self):
        self.v=MP()
        self.ptr=byref(self.v)
        init(self.ptr)
    def __del__(self): clear(self.ptr)
    def __mul__(self,other):
        z=Z()
        if isinstance(other,int): ui(z.ptr,self.ptr,other)
        else: mul(z.ptr,self.ptr,other.ptr)
        return z
    def __sub__(self,other):
        z=Z(); sub(z.ptr,self.ptr,other.ptr); return z
    def __neg__(self):
        z=Z(); neg(z.ptr,self.ptr); return z
    def __floordiv__(self,other):
        assert other.v.size
        z=Z(); divexact(z.ptr,self.ptr,other.ptr); return z
    def bytes(self):
        n=(siz(self.ptr,2)+7)//8
        buf=create_string_buffer(n)
        count=c_size_t()
        exp(buf,byref(count),-1,1,0,0,self.ptr)
        return buf.raw[:count.value]
    @staticmethod
    def load(b):
        z=Z()
        if b:
            buf=(__import__('ctypes').c_char*len(b)).from_buffer(b)
            imp(z.ptr,len(b),-1,1,0,0,buf)
        return z

def discr(f):
    # Subresultant PRS in the normal (degree drops by one) case.
    # After the first pseudo-remainder the exact divisor is lc(old f)^2.
    # On a degree skip, do not infer anything from this shortcut.
    m=len(f)-1
    a=f
    b=[f[i]*i for i in range(1,len(f))]
    denominator=None
    while len(b)>1:
        lc=b[-1]
        A=a[-1]
        first=[lc*a[0]]+[lc*x-A*y for x,y in zip(a[1:-1],b[:-1])]
        B=first[-1]
        h=[lc*x-B*y for x,y in zip(first[:-1],b[:-1])]
        if denominator is not None: h=[v//denominator for v in h]
        if not h[-1].v.size: return None
        denominator=lc*lc
        a,b=b,h
    v=b[0]//f[-1]
    return -v if (m*(m-1)//2)%2 else v

def info(H):
    m=len(H)-1
    k=2*m-2
    # Generic discriminant: Sylvester determinant divided by its indeterminate
    # leading coefficient; <=(2m-1)! terms of norm <=m^m. Homogeneous degree k.
    B=factorial(2*m-1)*m**m*max(sum(map(abs,T.values())) for T in H)**k
    width=((2*B).bit_length()+7)//8
    dx=max(p for T in H for p,h in T)
    dy=max(h for T in H for p,h in T)
    stride=k*dx+1
    maxpos=max(p+h*stride for T in H for p,h in T)
    return width,stride,(k*maxpos+1)*width,dx,dy

def pack(T,stride,width):
    N=(max(p+h*stride for p,h in T)+1)*width
    pos=bytearray(N)
    negative=None
    for (p,h),c in T.items():
        i=(p+h*stride)*width
        if c<0:
            if negative is None: negative=bytearray(N)
            arr=negative
        else: arr=pos
        d=abs(c)
        n=(d.bit_length()+7)//8
        assert n<=width
        arr[i:i+n]=d.to_bytes(n,'little')
    z=Z.load(pos)
    return z if negative is None else z-Z.load(negative)

def verify(H):
    w,stride,n,dx,dy=info(H)
    assert all(H[i].get((0,0),0)>0 and min(H[i].values())>=0 for i in (0,-1))
    v=discr([pack(T,stride,w) for T in H])
    if v is None or v.v.size<=0: return "nonpositive value or skipped PRS degree",None
    buf=v.bytes()
    # Pad the highest digit so it, too, has a well-defined sign bit.
    buf+=b'\0'*((-len(buf))%w)
    assert len(buf)<=n
    negative=sum(x>=128 for x in buf[w-1::w])
    c0=int.from_bytes(buf[:w],'little')
    return ("all coefficients nonnegative" if not negative and c0>0
            else "uncertified coefficient signs"),c0

def from_int(n):
    return Z.load(bytearray(n.to_bytes((n.bit_length()+7)//8,'little')))

from sympy.polys.euclidtools import dup_discriminant
from sympy import ZZ
for m in range(2,8):
    f=[7+3*i*i+i**3 for i in range(m+1)]
    v=discr(list(map(from_int,f)))
    assert v is not None
    d=int.from_bytes(v.bytes(),'little')*(1 if v.v.size>0 else -1)
    assert d==dup_discriminant(f[::-1],ZZ),(m,d,dup_discriminant(f[::-1],ZZ))

start=monotonic()
items=[]
pairs=[(7,5),(10,2)]+[(a,r-a) for r in range(13,16) for a in range(2,r-1)]
for a,b in pairs:
    H=table(a,b)
    items.append((info(H)[2],a,b,H))
print("disk-free packed output size ranges (MiB) by rank:",
      [(r,round(min(n for n,a,b,H in items if a+b==r)/2**20,2),
        round(max(n for n,a,b,H in items if a+b==r)/2**20,2))
       for r in range(12,16)],flush=True)
done=[]
for n,a,b,H in sorted(items,key=lambda z:z[:3]):
    # Keep peak temporary allocation bounded; later batches can use a
    # different certificate if a discriminant is too large to pack.
    if n>12*2**20 or monotonic()-start>175: break
    s0=monotonic()
    status,c0=verify(H)
    done.append((a,b,status))
    print("pair",(a,b),"MiB",round(n/2**20,2),status,
          "seconds",round(monotonic()-s0,2),
          "constant check" if (a,b)==(7,5) else "",
          c0 if (a,b)==(7,5) else "",flush=True)
print("completed",done,"elapsed",round(monotonic()-start,1),flush=True)
```
