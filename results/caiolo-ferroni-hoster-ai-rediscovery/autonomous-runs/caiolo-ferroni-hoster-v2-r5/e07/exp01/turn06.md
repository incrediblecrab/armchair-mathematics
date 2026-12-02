```python
from functools import cache
from math import comb, factorial, gcd
from time import monotonic
from ctypes import (CDLL, Structure, POINTER, byref, c_int, c_ulong, c_void_p,
                    c_size_t, c_char, create_string_buffer)
from ctypes.util import find_library

@cache
def Q(n,k,q):
    if k==0 or k==n: return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)

@cache
def span(j,k,s,major):
    if k<j: return 0
    N=(s**j-1)//(s-1)
    if not N: return int(k==0)
    if major:
        return comb(N+k-1,k)+sum(Q(j,h,s)*span(h,k,s,major) for h in range(j))
    if k>N: return 0
    return comb(N,k)-sum(Q(j,h,s)*span(h,k,s,major) for h in range(j))

@cache
def adm(j,k,e,s,major):
    return sum(Q(j,h,s)*span(h,k,s,major)
               for h in range(max(0,k-e+1),min(k,j)+1))

@cache
def L(d,major):
    return tuple((1 if major else (-1)**i)*comb(d-i,i) for i in range(d//2+1))

def rows(n):
    return [[0]*(i//2+1) for i in range(n)]

def add(p,v,c):
    for i,x in enumerate(v): p[i]+=c*x

def finish(R,dual,major):
    n=len(R)
    g=[0]*((n-dual)//2+1)
    for h,p in enumerate(R):
        d=n-h
        for j,c in enumerate(L(d-dual,major)):
            z=c if major or d%2 else -c
            for i,v in enumerate(p): g[i+j]+=z*v
    return tuple(g)

@cache
def lower(f,k,q,major):
    if not f+k: return (1,)
    R=rows(f+k)
    for p in range(f+1):
        for h in range(k+1):
            if (p,h)!=(f,k):
                add(R[p+h],lower(p,h,q,major),Q(f,p,q)*comb(k,h))
    return finish(R,0,major)

def gamma(a,b,q,s,major=False):
    U=[]
    for j in range(b+1):
        R=rows(a+j)
        for f in range(a):
            cf=Q(a,f,q)
            for k in range(a+j-f):
                m=adm(j,k,a-f,s,major)
                if m: add(R[f+k],lower(f,k,q,major),cf*m)
        for h,p in enumerate(U): add(R[a+h],p,Q(j,h,s))
        U.append(finish(R,int(j==b),major))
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
                c=w%base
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

lib=CDLL(find_library("gmp"))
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
            buf=(c_char*len(b)).from_buffer(b)
            imp(z.ptr,len(b),-1,1,0,0,buf)
        return z

def discr(f):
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

def horner(c,x):
    z=0
    for v in reversed(c): z=z*x+v
    return z

def pack(c,w):
    buf=bytearray(len(c)*w)
    minus=None
    for j,z in enumerate(c):
        if z<0:
            if minus is None: minus=bytearray(len(buf))
            target=minus
        else: target=buf
        n=(abs(z).bit_length()+7)//8
        assert n<=w
        target[j*w:j*w+n]=abs(z).to_bytes(n,'little')
    ans=Z.load(buf)
    return ans if minus is None else ans-Z.load(minus)

def dense(T):
    R=[[] for _ in range(max(h for p,h in T)+1)]
    for (p,h),c in T.items():
        row=R[h]
        if p>=len(row): row.extend([0]*(p+1-len(row)))
        row[p]=c
    return R

class Budget(Exception): pass
start=monotonic()
def checktime():
    if monotonic()-start>235: raise Budget()

def certificate(a,b):
    H=table(a,b)
    m=len(H)-1
    k=2*m-2
    assert all(H[i].get((0,0),0)>0 and min(H[i].values())>=0 for i in (0,-1))
    dx=max(p for T in H for p,h in T)
    dy=max(h for T in H for p,h in T)
    if dx>dy:
        H=[{(h,p):c for (p,h),c in T.items()} for T in H]
        dx,dy=dy,dx
    D,E=k*dx,k*dy
    H=list(map(dense,H))
    # Sample X at the signed integers nearest zero. Preserve full powers
    # of Y by Kronecker substitution. Then interpolate just the short axis.
    # A translated interpolation origin does not change the factorial divisors.
    lo=-(D//2)
    radius=max(-lo,lo+D)
    limit=max(sum(horner(list(map(abs,row)),radius) for row in R) for R in H)
    bound=factorial(2*m-1)*m**m*limit**k
    width=((2*bound).bit_length()+7)//8
    # Decode each sample with balanced digits. Keep a compact adaptive byte
    # width per sample; no common giant-integer differences are retained.
    samples=[]
    for x in range(lo,lo+D+1):
        checktime()
        coeff=[[horner(row,x) for row in R] for R in H]
        # At a degenerate specialization, use a small positive shift of the
        # whole sample grid instead, rather than a dropped-degree discriminant.
        if not any(coeff[-1]):
            return "degree drop at interpolation node",x
        local=max(sum(map(abs,c)) for c in coeff)
        w=((2*factorial(2*m-1)*m**m*local**k).bit_length()+7)//8
        z=discr([pack(c,w) for c in coeff])
        if z is None: return "specialized PRS degree skip",x
        buf=z.bytes()
        assert len(buf)<=(E+1)*w
        samples.append((buf,w,1 if z.v.size>0 else -1,0))
    sampling_time=round(monotonic()-start,1)
    # Interpolate 12 Y-coefficients in parallel, separated by wide lanes.
    # No carries in the final monomial coefficients: the discriminant l1
    # bound at radius >=1 also bounds all of those coefficients.
    c0=None
    nonzeros=0
    max_negative=0
    for j in range(0,E+1,12):
        checktime()
        n=min(12,E+1-j)
        col=[]
        for i,(buf,w,sign,carry) in enumerate(samples):
            block=bytearray(n*width)
            for l in range(n):
                b=buf[(j+l)*w:(j+l+1)*w]
                digit=int.from_bytes(b,'little')+carry
                carry=int(digit>=1<<(8*w-1))
                if carry: digit-=1<<(8*w)
                # Store signed lanes by evaluating the short block exactly.
                block[l*width:(l+1)*width]=(digit%(1<<(8*width))).to_bytes(width,'little')
            packed=int.from_bytes(block,'little')
            for l in range(n):
                if block[(l+1)*width-1]>=128: packed-=1<<((l+1)*8*width)
            col.append(sign*packed)
            samples[i]=(buf,w,sign,carry)
        A=[]
        while col:
            v,rem=divmod(col[0],factorial(len(A)))
            assert not rem
            A.append(v)
            col=[y-x for x,y in zip(col,col[1:])]
        C=[]
        for i in reversed(range(len(A))):
            h=i+lo
            C=([A[i]-h*C[0]]+[u-h*v for u,v in zip(C,C[1:])]+[C[-1]]
               if C else [A[i]])
        for i,v in enumerate(C):
            for l in range(n):
                digit=v%(1<<(8*width))
                if digit>=1<<(8*width-1): digit-=1<<(8*width)
                v=(v-digit)>>(8*width)
                max_negative+=digit<0
                nonzeros+=digit!=0
                if i==j==l==0: c0=digit
            assert not v
    assert all(not carry for buf,w,sign,carry in samples)
    return ("continuous quadrant" if c0>0 and not max_negative else "uncertified",
            (D,E,nonzeros,max_negative,c0.bit_length(),sampling_time))

# Negative integer interpolation nodes can degenerate identically (e.g. s=0).
# If so, retry on 0,...,D using the same routine with nonnegative nodes.
import inspect
try:
    source=inspect.getsource(certificate)
except (OSError, TypeError):
    source=None
if source:
    exec(source.replace("def certificate(", "def positive_nodes(")
               .replace("lo=-(D//2)","lo=0"))

pairs=[(7,5),(4,9),(5,8),(6,7),(7,6),(8,5),(9,4),(10,3),
       (4,10),(5,9),(6,8),(7,7),(8,6),(9,5),(10,4),(11,3),(12,2),
       (3,12),(4,11),(5,10),(6,9),(7,8),(8,7),(9,6),(10,5),(11,4),(12,3),(13,2)]
done=[]
for a,b in pairs:
    try:
        result=certificate(a,b)
        if result[0] in ("degree drop at interpolation node","specialized PRS degree skip") and source:
            result=positive_nodes(a,b)
    except Budget:
        print("budget reached during",(a,b),flush=True)
        break
    print((a,b),result,"elapsed",round(monotonic()-start,1),flush=True)
    if result[0]=="continuous quadrant": done.append((a,b))
print("certified this run",done,flush=True)
```
