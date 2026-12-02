```python
from math import comb, factorial
from functools import lru_cache
from ctypes.util import find_library
import ctypes as ct
import time
from collections import Counter

start = time.monotonic()
N = 257
fac = [factorial(r) for r in range(N+1)]
u = [fac[:k+1] + [0]*(N-k) for k in range(N+1)]
u[1] = [1]*(N+1)
for r in range(1,N):
    b = [comb(r,i) for i in range(r+1)]
    w = [z*z for z in b]
    v = [(b[i]-b[i-1])**2 for i in range(1,(r+2)//2)]
    for k in range(2,r+1):
        a,c,e = u[k-1:k+2]
        c[r+1] = (sum(q*e[i]*a[r-i] for i,q in enumerate(w))
                  - sum(q*c[i]*c[r+1-i] for i,q in enumerate(v,1)))
P = [[1]] + [[0]+[u[k][r]-u[k-1][r] for k in range(1,r+1)]
             for r in range(1,N+1)]
B = []
for r in range(N):
    acc,row = 0,[]
    for i,p in enumerate(P[r]):
        acc += (r+1)*p-P[r+1][i]
        row.append(acc)
    assert row[-1] == P[r+1][-1] and min(row) >= 0
    assert sum(P[r]) == fac[r] and sum(row) <= (r+1)*fac[r]
    B.append(row)
assert sum(P[N]) == fac[N] and B[0] == [1]
assert all(u[2][r] == comb(2*r,r)//(r+1) for r in range(N+1))

# Kronecker substitution with GMP; all exported digits are nonnegative.
gmp = ct.CDLL(find_library("gmp"))
class Z(ct.Structure):
    _fields_ = [("alloc",ct.c_int),("size",ct.c_int),("limbs",ct.c_void_p)]
    def __init__(self):
        super().__init__()
        init(ct.byref(self))
    def __del__(self):
        clear(ct.byref(self))
Zp = ct.POINTER(Z)
def bind(name,*args):
    f = getattr(gmp,"__gmpz_"+name)
    f.argtypes,f.restype = args,None
    return f
init,clear = bind("init",Zp),bind("clear",Zp)
imp = bind("import",Zp,ct.c_size_t,ct.c_int,ct.c_size_t,ct.c_int,ct.c_size_t,ct.c_void_p)
exp = bind("export",ct.c_void_p,ct.c_void_p,ct.c_int,ct.c_size_t,ct.c_int,ct.c_size_t,Zp)
mul = bind("mul",Zp,Zp,Zp)
@lru_cache(None)
def packed(r,w):
    out = []
    for row in (P[r],B[r]):
        raw = b"".join(x.to_bytes(w,"little") for x in row)
        z = Z()
        imp(ct.byref(z),len(raw),-1,1,0,0,raw)
        out.append(z)
    return out
scratch = Z()
def prod(a,b,size):
    mul(ct.byref(scratch),ct.byref(a),ct.byref(b))
    raw = bytearray(size)
    exp(ct.addressof(ct.c_char.from_buffer(raw)),None,-1,1,0,0,ct.byref(scratch))
    return memoryview(raw)

def conv(a,b,d):
    return sum(a[i]*b[d-i] for i in range(max(0,d-len(b)+1),min(d+1,len(a))))
stats = Counter()
bydegree,bygap = Counter(),Counter()
firstdegree = {}
lowest_touch = None
negative_D = None
frombytes = int.from_bytes
for n in range(1,257):
    ncap = (n+15)//16*16
    if n%16 == 1: packed.cache_clear()
    for s in range(n):
        gap,L = n-s,s+n+1
        scap = (s+15)//16*16
        # The largest possible product coefficient is bounded by the
        # product of the row sums, at most (ncap+1)*ncap!*scap!.
        w = ((fac[ncap]*fac[scap]*(ncap+1)).bit_length()+7)//8
        p,b = packed(s,w)
        q,e = packed(n,w)
        X,Y,V = (prod(a,f,L*w) for a,f in ((p,e),(b,q),(p,q)))
        prevc = 0
        bad,Ds = [],[]
        cn=hn=cz=hz=0
        for d in range(L):
            sl = slice(d*w,(d+1)*w)
            c = frombytes(X[sl],"little")-frombytes(Y[sl],"little")
            h = gap*frombytes(V[sl],"little")-c
            Ds.append(h+prevc)
            prevc = c
            cn += c<0
            hn += h<0
            cz += c==0
            hz += h==0
            if c<0 or h<0: bad.append((d,c,h))
        Ds.append(prevc)
        stats.update(pairs=1,degrees=L,cneg=cn,hneg=hn,czero=cz,hzero=hz,
                     badpairs=int(bool(bad)),Dneg=sum(z<0 for z in Ds),Dzero=Ds.count(0))
        if min(Ds)<0 and negative_D is None:
            d = next(i for i,z in enumerate(Ds) if z<0)
            actual = conv(P[s],P[n+1],d)-conv(P[s+1],P[n],d)
            assert actual == Ds[d]
            negative_D = (s+1,n,d,actual)
        for d,c,h in bad:
            # Independently compute BOTH affected original coefficients for EVERY failure.
            D,E = (conv(P[s],P[n+1],i)-conv(P[s+1],P[n],i) for i in (d,d+1))
            assert [D,E] == Ds[d:d+2]
            ex = (s,n,d,c,h,D,E)
            if d not in firstdegree: firstdegree[d] = ex
            if lowest_touch is None or min(D,E)<min(lowest_touch[-2:]): lowest_touch = ex
            bydegree[d] += 1
            bygap[gap] += 1
            stats["touched_nonpositive"] += (D<=0)+(E<=0)
    if n in (40,128,192,224,256) or time.monotonic()-start > 260:
        print("through n =",n,"elapsed =",round(time.monotonic()-start,1),
              "stats =",dict(stats),flush=True)
    if time.monotonic()-start > 260: break
print("last n",n,"failures by degree",sorted(bydegree.items()),"by gap",sorted(bygap.items()))
print("first (s,n) per failed degree",[(d,ex[:2]) for d,ex in sorted(firstdegree.items())])
print("least affected D witness (s,n,d,C,H,D_d,D_{d+1})",lowest_touch,
      "original counterexample",negative_D)
```
