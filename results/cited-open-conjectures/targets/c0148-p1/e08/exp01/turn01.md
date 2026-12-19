```python
import os, tempfile, time
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="three_column_pieri_"))
src = r'''
from collections import Counter
from functools import lru_cache
from math import comb, factorial
import time

try:
    from gmpy2 import mpz, divexact
    def divisor(v):
        w = mpz(v)
        return lambda x: int(divexact(mpz(x), w))
    backend = "gmpy2"
except ImportError:
    import ctypes as ct
    from ctypes.util import find_library
    libname = find_library("gmp")
    if libname:
        lib = ct.CDLL(libname)
        class Z(ct.Structure):
            _fields_ = [("alloc", ct.c_int), ("size", ct.c_int), ("data", ct.c_void_p)]
        P = ct.POINTER(Z)
        def bind(name, args, rest=None):
            f = getattr(lib, "__gmpz_" + name)
            f.argtypes, f.restype = args, rest
            return f
        init = bind("init", [P])
        clear = bind("clear", [P])
        imp = bind("import", [P,ct.c_size_t,ct.c_int,ct.c_size_t,ct.c_int,ct.c_size_t,ct.c_void_p])
        exp = bind("export", [ct.c_void_p,ct.c_void_p,ct.c_int,ct.c_size_t,ct.c_int,ct.c_size_t,P], ct.c_void_p)
        divex = bind("divexact", [P,P,P])
        nbits = bind("sizeinbase", [P,ct.c_int], ct.c_size_t)
        class Box:
            def __init__(self):
                self.z = Z()
                init(self.z)
            def __del__(self):
                clear(self.z)
            def put(self, a):
                b = a.to_bytes((a.bit_length()+7)//8, "little")
                imp(self.z,len(b),-1,1,0,0,b)
            def get(self):
                b = ct.create_string_buffer((nbits(self.z,2)+7)//8)
                exp(b,None,-1,1,0,0,self.z)
                return int.from_bytes(b.raw,"little")
        def divisor(v):
            a,b,c = Box(),Box(),Box()
            b.put(abs(v))
            def quotient(x):
                if not x: return 0
                a.put(abs(x))
                divex(c.z,a.z,b.z)
                y = c.get()
                return -y if (v<0) != (x<0) else y
            return quotient
        backend = "libgmp"
    else:
        def divisor(v):
            return lambda x: x//v
        backend = "Python integers"

@lru_cache(None)
def shapes(n):
    return tuple((n-b-c,b,c) for c in range(n//3+1)
                 for b in range(c,(n-c)//2+1))

@lru_cache(None)
def rows(h):
    return tuple(sum(i<z for z in h) for i in range(h[0]))

def strip(h,v):
    return h[0]>=v[0]>=h[1]>=v[1]>=h[2]>=v[2]

def factors(h,K):
    return Counter(rows(h)[i]-j-1+K*(z-i)
                   for j,z in enumerate(h) for i in range(z))

def psi(h,v,K):
    # b_h/b_v on the old cells in added columns but not in added rows.
    a,b = rows(h),rows(v)
    out = Counter()
    for j in range(3):
        if h[j]==v[j]: continue
        for i in range(v[j]):
            if a[i]!=b[i]: continue
            arm = b[i]-j-1
            for z,sgn in ((h[j],1),(v[j],-1)):
                out[arm+K*(z-i)] += sgn
                out[arm+1+K*(z-i-1)] -= sgn
    return out

def times(x,fs,W):
    for k in fs:
        x -= x << (k*W)
    return x

def base(h,K,W):
    # The cell-product version of (5.1), followed by ordinary Schur Pieri.
    n=sum(h)
    vals=[]
    for p in range(h[1]+1):
        x=1
        for j,z in enumerate(h):
            for i in range(z):
                if i<p:
                    x -= x << ((rows(h)[i]-j-1+K*(z-i))*W)
                elif (i,j)==(p,0):
                    x -= x << (K*(n-2*p)*W)
                else:
                    x = (x << (j*W)) - (x << (K*(i-p)*W))
        vals.append(x)
    return {(n-b,b,0):sum(vals[b:]) for b in range(h[1]+1)}

def generic(n,K,W):
    hs=shapes(n)
    hooks={h:factors(h,K) for h in hs}
    out={}
    for h in hs:
        r=h[2]
        if not r:
            out[h]=base(h,K,W)
            continue
        v=h[:2]+(0,)
        lower=base(v,K,W)
        product={}
        for l in hs:
            if l[2]>r: continue
            z=sum(x for u,x in lower.items() if strip(l,u))
            if z: product[l]=z
        f=hooks[h].copy()
        f.subtract(factors(v,K))
        terms=[(1,product,f)]
        for g in hs:
            if g[2]>=r: break
            if not strip(g,v): continue
            f=hooks[h].copy()
            f.subtract(hooks[g])
            f.update(psi(g,v,K))
            terms.append((-1,out[g],f))
        # The target has psi'=1. Clear the other generic denominators
        # before division; t=q^(-d) has not been substituted.
        den=Counter()
        for _,_,f in terms:
            for k,e in f.items():
                if e<0: den[k]=max(den[k],-e)
        D=times(1,den.elements(),W)
        divide=divisor(D)
        acc={}
        for sgn,col,f in terms:
            f.update(den)
            assert all(e>=0 for e in f.values())
            fs=tuple(sorted(f.elements()))
            for l,x in col.items():
                acc[l]=acc.get(l,0)+sgn*times(x,fs,W)
        out[h]={l:divide(x) for l,x in acc.items() if x}
        assert out[h][h]==times(1,hooks[h].elements(),W)
    return out

@lru_cache(None)
def partcounts(n,m,b):
    if n==0 or m==0: return int(n==0 and m==0)
    if n<m or n>m*b: return 0
    return sum(partcounts(n-a,m-1,a) for a in range(1,min(b,n-m+1)+1))

def splitrows(x,R,K,W):
    # Balanced digits in radix (2^W)^K, one digit for each t-degree.
    size=K*W//8
    half=1<<(8*size-1)
    bias=int.from_bytes(half.to_bytes(size,"little")*(R+1),"little")
    y=(x+bias).to_bytes(size*(R+1),"little")
    return [int.from_bytes(y[i:i+size],"little")-half for i in range(0,len(y),size)]

def specialize(rr,step):
    # rr is in ascending t-degree; after the q^(dR) shift it is in
    # descending q-block order. Carries permit overlapping blocks.
    mask=(1<<step)-1
    carry=0
    pieces=[]
    for a in reversed(rr):
        z=a+carry
        pieces.append((z&mask).to_bytes(step//8,"little"))
        carry=z>>step
    return int.from_bytes(b"".join(pieces),"little")+(carry<<(step*len(rr)))

def run(n):
    tic=time.monotonic()
    K=n+1
    Rmax=n*(n+1)//2
    top=2*n*Rmax+n
    # By (2.5) a single monomial coordinate has l1 norm <= 2^n n!;
    # alternant extraction of a Schur coordinate adds at most n! terms.
    # Dividing by (1-q)^n then costs at most this binomial per coefficient.
    bound=(1<<n)*factorial(n)**2*comb(top+n-1,n-1)
    W=((bound.bit_length()+2+7)//8)*8
    B=1<<W
    out=generic(n,K,W)
    split_time=time.monotonic()-tic
    D=(B-1)**n
    divide=divisor(D)
    high=int.from_bytes((B//2).to_bytes(W//8,"little")*(top+1),"little")
    total=forced=zero=nonzero=rect=mixed=0
    example=None
    for h,col in out.items():
        if h[0]<4 or not h[2]: continue
        mu=rows(h)
        R=sum(z*(z+1)//2 for z in h)
        layers={l:splitrows(x,R,K,W) for l,x in col.items() if n-l[0]>=5}
        for d in range(1,2*n+1):
            m=max(i+(a+d-1)//d for i,a in enumerate(mu))
            expected=sum(partcounts(n,L,n) for L in range(m,n-4))
            keep=[l for l in shapes(n) if m<=l[0]<=n-5]
            total+=expected
            forced+=expected-len(keep)
            if h[0]==h[1]==h[2]: rect+=len(keep)
            if h[0]>h[1]>h[2]: mixed+=len(keep)
            for l in keep:
                rr=layers.get(l)
                if rr is None:
                    zero+=1
                    continue
                numerator=specialize(rr,d*W)
                if not numerator:
                    zero+=1
                    continue
                z=divide(numerator)
                nonzero+=1
                bad=z&high
                if bad or z<0:
                    assert bad
                    i=((bad&-bad).bit_length()-1)//W
                    a=((z>>(W*i))&(B-1))-B
                    print("NEGATIVE",dict(mu=mu,lam=rows(l),d=d,degree=i-d*R,coefficient=a),flush=True)
                    return False
                if n==12 and h==(6,4,2) and l==(7,4,1) and d==2:
                    assert z*D==numerator
                    digits=[]
                    while z:
                        digits.append(z&(B-1))
                        z>>=W
                    example=(mu,rows(l),d,next(i for i,a in enumerate(digits) if a)-d*R,
                             len(digits)-1-d*R,sum(digits),max(digits))
    assert forced+zero+nonzero==total
    print(dict(n=n,shapes=sum(h[0]>=4 and h[2]>0 for h in out),
               eligible=total,zero_width_gt_3=forced,zero_width_le_3=zero,
               nonzero=nonzero,negative=0,rectangle_width_le_3=rect,
               three_distinct_width_le_3=mixed,example=example,
               generic_seconds=round(split_time,2),seconds=round(time.monotonic()-tic,2)),flush=True)
    return True

def check():
    # The second paper (33), independently of the Pieri implementation.
    W,K=64,5
    q=1<<W
    t=q**K
    got=generic(4,K,W)[(2,1,1)][(2,2,0)]
    assert got==(1-t)**2*(q-t)*(1-q*t)*(1+q*t)
    assert divisor(-105)(-105*2**313)==2**313
'''
path = work/"pieri.py"
path.write_text(src)
ns = {}
exec(compile(src,str(path),"exec"),ns)
print("module",path,"backend",ns["backend"],flush=True)
ns["check"]()
start=time.monotonic()
last=0
for n in range(12,23):
    if time.monotonic()-start+max(2.4*last,2)>260:
        print("resume at",n,flush=True)
        break
    t0=time.monotonic()
    if not ns["run"](n): break
    last=time.monotonic()-t0
```
