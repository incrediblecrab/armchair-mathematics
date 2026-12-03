```python
from collections import Counter
from functools import cache
from fractions import Fraction
from math import comb, factorial, lcm, prod
import time
import sympy as sp

try:
    from gmpy2 import mpz, divexact
    def divisor(y):
        b = mpz(y)
        return lambda x: int(divexact(mpz(x), b))
except ImportError:
    import ctypes as ct
    from ctypes.util import find_library
    name = find_library("gmp")
    if name:
        lib = ct.CDLL(name)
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
        exdiv = bind("divexact", [P,P,P])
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
        def divisor(y):
            a,b,c = Box(),Box(),Box()
            b.put(abs(y))
            def quotient(x):
                if not x:
                    return 0
                a.put(abs(x))
                exdiv(c.z,a.z,b.z)
                u = c.get()
                return -u if (x<0)!=(y<0) else u
            return quotient
    else:
        def divisor(y):
            def quotient(x):
                u,r = divmod(x,y)
                assert not r
                return u
            return quotient

@cache
def shapes(n):
    return tuple((n-b-c,b,c) for c in range(n//3+1)
                 for b in range(c,(n-c)//2+1))

@cache
def rows(h):
    return tuple(sum(i<z for z in h) for i in range(h[0]))

def strip(h,v):
    return h[0]>=v[0]>=h[1]>=v[1]>=h[2]>=v[2]

def hooks(h,K):
    return Counter(rows(h)[i]-j-1+K*(z-i)
                   for j,z in enumerate(h) for i in range(z))

def psi(h,v,K):
    f = Counter()
    for j in range(3):
        if h[j]==v[j]:
            continue
        for i in range(v[j]):
            if rows(h)[i]!=rows(v)[i]:
                continue
            arm = rows(v)[i]-j-1
            for z,s in ((h[j],1),(v[j],-1)):
                f[arm+K*(z-i)] += s
                f[arm+1+K*(z-i-1)] -= s
    return f

def times(x,fs,W):
    for k in fs:
        x -= x << (k*W)
    return x

def base(h,K,W):
    n = sum(h)
    vals = []
    for p in range(h[1]+1):
        x = 1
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
    hs = shapes(n)
    c = {h:hooks(h,K) for h in hs}
    out = {}
    for h in hs:
        r = h[2]
        if not r:
            out[h] = base(h,K,W)
            continue
        v = h[:2]+(0,)
        lower = base(v,K,W)
        product = {l:sum(x for u,x in lower.items() if strip(l,u))
                   for l in hs if l[2]<=r}
        f = c[h].copy()
        f.subtract(hooks(v,K))
        terms = [(1,product,f)]
        for g in hs:
            if g[2]>=r:
                break
            if strip(g,v):
                f = c[h].copy()
                f.subtract(c[g])
                f.update(psi(g,v,K))
                terms.append((-1,out[g],f))
        den = Counter()
        for _,_,f in terms:
            for k,e in f.items():
                if e<0:
                    den[k] = max(den[k],-e)
        D = times(1,den.elements(),W)
        divide = divisor(D)
        acc = {}
        for sign,col,f in terms:
            f.update(den)
            assert all(e>=0 for e in f.values())
            fs = tuple(sorted(f.elements()))
            for l,x in col.items():
                if x:
                    acc[l] = acc.get(l,0)+sign*times(x,fs,W)
        out[h] = {l:divide(x) for l,x in acc.items() if x}
        assert out[h][h]==times(1,c[h].elements(),W)
    return out

def R(h):
    return sum(z*(z+1)//2 for z in h)

def layers(x,h,K,W):
    size = K*W//8
    half = 1<<(8*size-1)
    count = R(h)+1
    bias = int.from_bytes(half.to_bytes(size,"little")*count,"little")
    y = (x+bias).to_bytes(size*count,"little")
    return [int.from_bytes(y[i:i+size],"little")-half for i in range(0,len(y),size)]

def specialize(rr,step):
    mask = (1<<step)-1
    carry = 0
    pieces = []
    for a in reversed(rr):
        z = a+carry
        pieces.append((z&mask).to_bytes(step//8,"little"))
        carry = z>>step
    return int.from_bytes(b"".join(pieces),"little")+(carry<<(step*len(rr)))

def digits(x,B):
    while x:
        a = (x+B//2)%B-B//2
        yield a
        x = (x-a)//B

@cache
def parts(n,b):
    if n==0:
        return ((),)
    return tuple((i,)+u for i in range(1,min(b,n)+1) for u in parts(n-i,i))

@cache
def character(lam,alpha):
    if not alpha:
        return int(not lam)
    m = len(lam)
    beta = tuple(x+m-i-1 for i,x in enumerate(lam))
    val = 0
    for i,x in enumerate(beta):
        y = x-alpha[0]
        if y<0 or y in beta:
            continue
        new = sorted(beta[:i]+(y,)+beta[i+1:],reverse=True)
        nu = tuple(z for j,b in enumerate(new) if (z:=b-m+j+1))
        val += (-1)**sum(y<b<x for b in beta)*character(nu,alpha[1:])
    return val

def inner_check(out,n,K,W):
    # Check every pair from the computed width-three subspace, starting
    # directly from (2.1), at the nonsingular point (q,t)=(2,3).
    B = 1<<W
    hs = shapes(n)
    alphas = parts(n,n)
    chars = {l:[character(rows(l),a) for a in alphas] for l in hs}
    weights = []
    for a in alphas:
        z = prod(k**m*factorial(m) for k,m in Counter(a).items())
        weights.append(Fraction(prod(1-2**i for i in a),
                                z*prod(1-3**i for i in a)))
    common = lcm(*(w.denominator for w in weights))
    weights = [int(w*common) for w in weights]
    vecs = []
    orth = 0
    for h in hs:
        vals = {}
        for l,x in out[h].items():
            vals[l] = sum(3**j*sum(a*2**i for i,a in enumerate(digits(v,B)))
                          for j,v in enumerate(layers(x,h,K,W)) if v)
        assert vals[h]==prod(1-2**(rows(h)[i]-j-1)*3**(z-i)
                             for j,z in enumerate(h) for i in range(z))
        v = [sum(w*chars[l][i] for l,w in vals.items()) for i in range(len(alphas))]
        for u in vecs:
            assert sum(a*b*w for a,b,w in zip(u,v,weights))==0
            orth += 1
        vecs.append(v)
    print("inner product (2.1):",len(hs),"hook diagonals and",orth,
          "off-diagonal inner products verified at (2,3)",flush=True)

def benchmarks():
    n,K,W = 12,13,384
    B = 1<<W
    out = generic(n,K,W)
    inner_check(out,n,K,W)
    q = sp.Symbol("q")
    for h,l,d in [((6,4,2),(7,4,1),2),((4,4,4),(6,4,2),1)]:
        rr = layers(out[h].get(l,0),h,K,W)
        z,rem = divmod(specialize(rr,d*W),(B-1)**n)
        assert not rem
        a = list(digits(z,B))
        if not a:
            print("zero benchmark",rows(h),rows(l),d,flush=True)
            continue
        lo = next(i for i,v in enumerate(a) if v)
        f = sp.Poly.from_list(a[lo:][::-1],q,domain=sp.ZZ)
        factors = []
        for j in range(f.degree()+1,1,-1):
            g = sp.Poly.from_list([1]*j,q,domain=sp.ZZ)
            while f.degree()>=g.degree() and f.rem(g).is_zero:
                f = f.exquo(g)
                factors.append(j)
        print("benchmark",dict(mu=rows(h),lam=rows(l),d=d,qshift=lo-d*R(h),
              qinteger_widths=factors,residual=str(f.as_expr()),
              highest=len(a)-1-d*R(h),value_at_one=sum(a)),flush=True)

def finish():
    start = time.monotonic()
    n,K = 22,23
    top = 2*n*(n*(n+1)//2)+n
    bound = (1<<n)*factorial(n)**2*comb(top+n-1,n-1)
    W = 8*((bound.bit_length()+9)//8)
    B = 1<<W
    out = generic(n,K,W)
    print("n=22 generic Pieri solved",round(time.monotonic()-start,2),"seconds",flush=True)
    bylen = Counter(map(len,parts(n,n)))
    high = int.from_bytes((B//2).to_bytes(W//8,"little")*(top+1),"little")
    D = (B-1)**n
    divide = divisor(D)
    total=forced=zero=positive=rect=mixed=0
    for h,col in out.items():
        if h[0]<4 or not h[2]:
            continue
        mu = rows(h)
        data = {l:layers(x,h,K,W) for l,x in col.items() if n-l[0]>=5}
        for d in range(1,2*n+1):
            m = max(i+(a+d-1)//d for i,a in enumerate(mu))
            expected = sum(bylen[L] for L in range(m,n-4))
            keep = [l for l in shapes(n) if m<=l[0]<=n-5]
            total += expected
            forced += expected-len(keep)
            if h[0]==h[1]==h[2]:
                rect += len(keep)
            if h[0]>h[1]>h[2]:
                mixed += len(keep)
            for l in keep:
                rr = data.get(l)
                if rr is None:
                    zero += 1
                    continue
                numerator = specialize(rr,d*W)
                if not numerator:
                    zero += 1
                    continue
                z = divide(numerator)
                bad = z&high
                if bad or z<0:
                    assert z*D==numerator
                    i = ((bad&-bad).bit_length()-1)//W
                    a = ((z>>(i*W))&(B-1))-B
                    print("CANDIDATE",dict(mu=mu,lam=rows(l),d=d,
                          degree=i-d*R(h),coefficient=a),flush=True)
                    return
                positive += 1
    nshapes = sum(h[0]>=4 and h[2]>0 for h in out)
    assert total==forced+zero+positive
    current = (nshapes,total,forced,zero,positive,rect,mixed)
    previous = [
        (12,4168,2854,169,1145,236,696),(14,6814,4715,336,1763,0,1040),
        (16,11213,7941,477,2795,0,1876),(19,19457,14307,809,4341,536,3000),
        (21,27806,20677,1087,6042,0,4448),(24,42559,32469,1665,8425,0,6256),
        (27,64798,50768,2160,11870,1004,9432),(30,90103,71609,3112,15382,0,12198),
        (33,126674,102522,3920,20232,0,16800),(37,185502,153513,5373,26616,1634,22302)]
    print("fields: mu count, eligible, width>3 zero, width<=3 zero, positive, rectangle eligible width<=3, three-distinct eligible width<=3")
    print("n=22",current,"negative 0",flush=True)
    print("12..22",tuple(map(sum,zip(*(previous+[current])))),"negative 0",flush=True)

benchmarks()
finish()
```
