```python
from functools import cache
from math import comb, factorial, gcd
from collections import Counter
from ctypes import (CDLL, Structure, POINTER, byref, c_int, c_ulong, c_void_p,
                    c_size_t, c_char, create_string_buffer)
from ctypes.util import find_library
from time import monotonic

# Try to finish the unbounded quadrants without large discriminants.
# If B(-t^2)=G(t)G(-t), a strict Kurtz certificate for B makes every
# zero of G real. Positivity of G's coefficients forces negative signs.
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
        return comb(N+k-1,k)+sum(Q(j,h,s)*span(h,k,s,True) for h in range(j))
    if k>N: return 0
    return comb(N,k)-sum(Q(j,h,s)*span(h,k,s,False) for h in range(j))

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
    base=1<<((2*K*max(limits)).bit_length()+1)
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
plus=bind("add",[P,P,P])
ui=bind("mul_ui",[P,P,c_ulong])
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
    def __add__(self,other):
        z=Z(); plus(z.ptr,self.ptr,other.ptr); return z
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

def pack(T,stride,w):
    n=(max(p+stride*h for p,h in T)+1)*w
    bs=[bytearray(n),bytearray(n)]
    for (p,h),c in T.items():
        i=(p+stride*h)*w
        z=abs(c).to_bytes((abs(c).bit_length()+7)//8,'little')
        assert len(z)<=w
        bs[c<0][i:i+len(z)]=z
    return Z.load(bs[0])-Z.load(bs[1])

def positive(z,w):
    if z.v.size<=0: return False
    b=z.bytes()
    b+=b'\0'*((-len(b))%w)
    return any(b[:w]) and max(b[w-1::w])<128

def graeffe(A):
    B=[]
    m=len(A)-1
    for i in range(m+1):
        v=A[i]*A[i]
        for j in range(1,min(i,m-i)+1):
            z=A[i-j]*A[i+j]*2
            v=v-z if j%2 else v+z
        B.append(v)
    return B

def certify(H,k):
    m=len(H)-1
    M=max(sum(map(abs,T.values())) for T in H)
    for _ in range(k): M=(m+1)*M*M
    bound=5*M*M
    w=((2*bound).bit_length()+7)//8
    stride=(2<<k)*max(p for T in H for p,h in T)+1
    A=[pack(T,stride,w) for T in H]
    for _ in range(k): A=graeffe(A)
    pos=[positive(v,w) for v in A]
    tests=[positive(A[i]*A[i]-A[i-1]*A[i+1]*4,w) for i in range(1,m)]
    return [i for i,v in enumerate(pos) if not v],[i+1 for i,v in enumerate(tests) if not v]

start=monotonic()
hard=[(a,r-a) for r in (14,15) for a in range(2,r-1)]
other=[(a,r-a) for r in range(5,14) for a in range(2,r-1)]
stats=Counter()
pending=[]
examples=[]
for a,b in hard+other:
    H=table(a,b)
    # Positivity of endpoints suffices to continue the negative root signs
    # from (2,2), even if inner G coefficient positivity were not checked.
    assert all(min(H[i].values())>=0 and H[i][0,0]>0 for i in (0,-1))
    outcome=None
    for k in (0,1):
        badpos,badsep=certify(H,k)
        if not badpos and not badsep:
            outcome=k
            break
    if outcome is None:
        pending.append((a,b,badpos,badsep))
    stats[a+b,outcome]+=1
    if a+b>=14:
        print((a,b),"Graeffe depth",outcome,"uncertified",badpos,badsep,
              "elapsed",round(monotonic()-start,1),flush=True)
    if (a,b) in ((2,3),(8,7)):
        g=gamma(a,b,2,2)
        B=graeffe(g)
        examples.append(((a,b),g,B,[B[i]**2-4*B[i-1]*B[i+1] for i in range(1,len(B)-1)]))
    if monotonic()-start>190: break
print("whole quadrant counts by (rank, sufficient Graeffe depth)",dict(stats),flush=True)
print("remaining",pending,flush=True)
print("checkpoint (a,b), G(2,2), transformed, strict margins",examples,flush=True)
for a,b,_,_ in pending:
    if monotonic()-start>225: break
    H=table(a,b)
    bp,bs=certify(H,2)
    print("depth 2",(a,b),"uncertified",bp,bs,"elapsed",round(monotonic()-start,1),flush=True)
```
