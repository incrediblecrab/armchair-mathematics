```python
import ctypes as C, ctypes.util, math, sys, time
from fractions import Fraction

start = time.monotonic()
groups = {}
for t in range(16, 33):
    c = next(i for i in range(1, 5) if i**3 >= t)
    groups["near", t] = [(t*t+2*t-a, t*t+2*t+a, 4*t) for a in range(2*c+1)]
for a in range(3):
    groups["wide", a] = [(730, 730+81*a, 108+3*a+b) for b in range(-12, 13)]
wanted = {s for group in groups.values() for m,n,d in group for s in (m-1,m,n,n+1)}
K = max(d-1 for group in groups.values() for m,n,d in group)
N = max(wanted)
L = N+K-1
bits = ((math.factorial(N).bit_length()+2*L.bit_length()+2*K+63)//64)*64
mask = (1 << bits)-1
cb = bits//8
slot = ((2*bits+L.bit_length()+63)//64)*8

g = C.CDLL(ctypes.util.find_library("gmp"))
class MPZ(C.Structure):
    _fields_ = [("alloc", C.c_int), ("size", C.c_int), ("data", C.c_void_p)]
def bind(s, args):
    f = getattr(g, "__gmpz_"+s)
    f.argtypes, f.restype = args, None
    return f
ptr = C.POINTER(MPZ)
init = bind("init",[ptr])
clear = bind("clear",[ptr])
imp = bind("import",[ptr,C.c_size_t,C.c_int,C.c_size_t,C.c_int,C.c_size_t,C.c_void_p])
mul = bind("mul",[ptr,ptr,ptr])
X,Y,Z = MPZ(),MPZ(),MPZ()
for z in (X,Y,Z): init(C.byref(z))
limbbits = C.c_int.in_dll(g,"__gmp_bits_per_limb").value
assert sys.byteorder == "little" and limbbits in (32,64)
def pack(x, z):
    b = b"".join(v.to_bytes(slot,"little") for v in x)
    imp(C.byref(z),len(b)//8,-1,8,-1,0,b)
def conv(a,b,lo,hi):
    if hi <= lo: return []
    if min(len(a),len(b)) <= 6:
        return [sum(a[i]*b[s-i] for i in range(max(0,s-len(b)+1),min(s+1,len(a)))) & mask
                for s in range(lo,hi)]
    pack(a,X)
    if a is b:
        mul(C.byref(Z),C.byref(X),C.byref(X))
    else:
        pack(b,Y)
        mul(C.byref(Z),C.byref(X),C.byref(Y))
    offset = lo*slot
    take = max(0,min(hi*slot,Z.size*(limbbits//8))-offset)
    raw = C.string_at(Z.data+offset,take) if take else b""
    return [int.from_bytes(raw[i:i+cb],"little") for i in range(0,(hi-lo)*slot,slot)]
def inverse(a,n):
    if n == 1: return [1]
    h = (n+1)//2
    low = inverse(a,h)
    err = conv(a[:n],low,h,n)
    return low + [(-x)&mask for x in conv(low[:n-h],err,0,n-h)]

odd = [1]
for s in range(1,L+1):
    odd.append((odd[-1]*(s//(s&-s))) & mask)
invodd = pow(odd[L],-1,1<<bits)
cur = [0]*(L+1)
for s in range(L,0,-1):
    cur[s] = ((invodd*invodd) << (2*s.bit_count())) & mask
    invodd = (invodd*(s//(s&-s))) & mask
cur[0] = 1
old = [1]
sample = wanted | set(range(1,11))
fac = {s:math.factorial(s) for s in sample}
odd2 = {s:odd[s]**2 & mask for s in sample}
catalan = {s:math.comb(2*s,s)//(s+1) for s in sample}
rows = {s:[0,1] for s in sample}
def coeff(s,t,d):
    return sum(rows[s][i]*rows[t][d-i] for i in range(1,d))
done = set()
print("N, K, initial bits:",N,K,bits,flush=True)
for k in range(1,K):
    n = len(cur)-1
    der = [(cur[i]*i)&mask for i in range(1,n+1)]
    rhs = conv(cur[:n],[(v*(i+1))&mask for i,v in enumerate(der)],0,n)
    other = [0]+conv(der,der,0,n-1)
    assert all((u-v)%4 == 0 for u,v in zip(rhs,other))
    pmask = (1 << (bits-2*k))-1
    rhs = [((u-v)>>2)&pmask for u,v in zip(rhs,other)]
    new = rhs if k==1 else [v&pmask for v in conv(rhs,inverse(old,n),0,n)]
    # Only the low bits surviving all previous divisions by four are valid.
    assert new[0] == 1, (k, hex(new[0]))
    for s in sample:
        y = ((new[s]-cur[s])*odd2[s]) & pmask
        shift = 2*s.bit_count()
        assert y % (1 << shift) == 0
        p = y >> shift
        assert p <= fac[s] < (1 << (bits-2*k-shift))
        if k==1: assert p+1 == catalan[s]
        rows[s].append(p)
        if s <= k+1: assert sum(rows[s]) == fac[s]
    old,cur = cur,new
    if (k+1)%16==0:
        print("width",k+1,"seconds",round(time.monotonic()-start,1),flush=True)
    for label,group in groups.items():
        if label in done or max(d-1 for m,n,d in group)>k+1: continue
        margins = []
        for m,t,d in group:
            A,B = coeff(m-1,t+1,d),coeff(m,t,d)
            if A<B: print("WITNESS",m,t,d,"A",hex(A),"B",hex(B),flush=True)
            margins.append(Fraction(A-B,B))
        j = min(range(len(group)),key=margins.__getitem__)
        floor9 = 10**9*margins[j]//1
        if label[0]=="near" and label[1]<=20:
            assert floor9 == [3428307,3059251,2746778,2479878,2250093][label[1]-16]
        print(label,"positive",sum(x>0 for x in margins),"of",len(group),
              "argmin",group[j],"floor(10^9 D/B)",floor9,
              "endpoint floors",(10**9*margins[0]//1,10**9*margins[-1]//1),
              "increasing",all(x<y for x,y in zip(margins,margins[1:])),
              "decreasing",all(x>y for x,y in zip(margins,margins[1:])),flush=True)
        done.add(label)
    if time.monotonic()-start > 290: break
print("completed groups",len(done),"of",len(groups),"last width",k+1,
      "seconds",round(time.monotonic()-start,1),flush=True)
for z in (X,Y,Z): clear(C.byref(z))
```
