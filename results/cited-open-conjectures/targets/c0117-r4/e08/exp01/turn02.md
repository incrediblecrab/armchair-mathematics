```python
import ctypes as C
from ctypes.util import find_library
from math import factorial, gcd, comb
from time import monotonic
from tempfile import mkdtemp
import os, pickle, sys

# T_k(z) is Gessel's determinant, [z^s]T_k=F_k(s)/(s!)^2.
# Set G_k=exp(-z)T_k. The two-variable Toda identity gives
# G_{k+1}G_{k-1}=G_k^2+(G_k theta^2 G_k-(theta G_k)^2)/z.
L, S, K = 640, 512, 320
b = factorial(S).bit_length()
while gcd((1 << b)-1, factorial(L)) != 1:
    b += 1
p = (1 << b)-1
assert p > factorial(S)
def red(x):
    x = (x & p) + (x >> b)
    x = (x & p) + (x >> b)
    return x-p if x >= p else x

lib = C.CDLL(find_library("gmp"))
assert sys.byteorder == "little" and C.c_int.in_dll(lib, "__gmp_bits_per_limb").value == 64
gm, gs = lib.__gmpn_mul, lib.__gmpn_sqr
gm.argtypes = [C.c_void_p, C.c_char_p, C.c_long, C.c_char_p, C.c_long]
gm.restype = C.c_ulong
gs.argtypes = [C.c_void_p, C.c_char_p, C.c_long]
gs.restype = None
bs = 8*((2*b + (L+1).bit_length() + 63)//64)
def mul(x, y, n):
    if n <= 0 or not x or not y:
        return []
    nx, ny = min(len(x), n), min(len(y), n)
    nz = min(n, nx+ny-1)
    if nx*ny <= 32:
        return [red(sum(x[i]*y[j-i] for i in range(max(0,j-ny+1), min(nx,j+1))))
                for j in range(nz)]
    a = b"".join(v.to_bytes(bs, "little") for v in x[:nx])
    out = C.create_string_buffer((nx+ny)*bs)
    if x is y:
        gs(out, a, nx*(bs//8))
    else:
        c = b"".join(v.to_bytes(bs, "little") for v in y[:ny])
        if nx < ny:
            nx, ny, a, c = ny, nx, c, a
        gm(out, a, nx*(bs//8), c, ny*(bs//8))
    z = memoryview(out).cast("B")
    return [red(int.from_bytes(z[i:i+bs], "little")) for i in range(0,nz*bs,bs)]

fac = [1]
for v in range(1,L+1):
    fac.append(fac[-1]*v)
expz = [pow(v, -1, p) for v in fac]
scale = [red((v % p)**2) for v in fac]
prev = [v if i%2 == 0 else p-v for i,v in enumerate(expz)]
g = mul(prev, [red(v*v) for v in expz], L+1)
assert g[:2] == [1,0]

def next_g(k, prev, g):
    T = len(g)-1
    u = g[k+1:]
    v = [red(i*x) for i,x in enumerate(u)]
    vv = [red(i*x) for i,x in enumerate(v)]
    r = [0]*T
    for d in range(k,T):
        r[d] = 2*g[d] + (d+1)**2*g[d+1] - prev[d]
    for off, sign, x, y in ((2*k+2,1,u,u), (2*k+1,1,u,vv), (2*k+1,-1,v,v)):
        for i,z in enumerate(mul(x,y,T-off),off):
            r[i] += sign*z
    r = [x % p for x in r]
    assert not any(r[:k+2])
    # Divide r by 1+z^k c; propagate solved coefficients to the right.
    c = prev[k:]
    def solve(lo,hi):
        if hi-lo <= k:
            return
        mid = (lo+hi)//2
        solve(lo,mid)
        z = mul(r[lo:mid], c, hi-lo-k)
        for i in range(max(mid,lo+k),hi):
            a = r[i]-z[i-lo-k]
            r[i] = a+p if a<0 else a
        solve(mid,hi)
    solve(k+2,T)
    r[0] = 1
    return r

start = monotonic()
work = mkdtemp(prefix="lis-adjacent-")
print("workspace",work,"modulus bits",b,flush=True)
# cols[k][s]=h_k(s); G_1 corresponds to F_1(s)=1.
cols = [[1]+[0]*S, [0]+[1]*S]
lastF = [1]*(S+1)
for k in range(1,K):
    new = next_g(k,prev,g)
    j = k+1
    end = min(S,len(new)-1)
    off = j+1
    z = mul(new[off:],expz,end-off+1)
    F = fac[:min(end+1,off)]
    for s in range(off,end+1):
        F.append(red(((expz[s]+z[s-off]) % p)*scale[s]))
    assert len(F) == end+1 and all(0 <= v <= fac[s] for s,v in enumerate(F))
    col = [v-lastF[s] for s,v in enumerate(F)]
    assert not any(col[:j]) and col[j] == 1 and all(v>0 for v in col[j:])
    if j == 2:
        assert all(F[s] == comb(2*s,s)//(s+1) for s in range(end+1))
    cols.append(col)
    lastF, prev, g = F, g, new
    if j % 32 == 0:
        print("width",j,"through size",end,"seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start > 247:
        print("stopping generation at",j,flush=True)
        break

path = os.path.join(work,"rows.pickle")
with open(path,"wb") as f:
    pickle.dump((cols,lastF,prev,g), f, protocol=5)
J = len(cols)-1
H = min(J,len(cols[-1])-1)
assert all(sum(cols[j][s] for j in range(s+1)) == fac[s] for s in range(H+1))
def Q(j,s):
    return cols[j][s+1]-cols[j-1][s]
stats = {}
fails = []
def rec(label, s, j, lhs, rhs):
    a = stats.setdefault(label,[0,0,0])
    sign = (lhs>rhs)-(lhs<rhs)
    a[1+sign] += 1
    if sign<0:
        fails.append((s,j,label,lhs,rhs))
for j in range(1,J+1):
    for s in range(j,len(cols[j])-2):
        rec("size",s,j,Q(j,s+1)*cols[j][s],Q(j,s)*cols[j][s+1])
    if j==J:
        continue
    for s in range(j+1,len(cols[j+1])-1):
        rec("width",s,j,Q(j+1,s)*cols[j][s],Q(j,s)*cols[j+1][s])
        rec("TP2",s,j,cols[j][s]*cols[j+1][s+1],cols[j+1][s]*cols[j][s+1])
print("complete rows through",H,"widths at size 512",sum(len(c)>512 for c in cols)-1)
print("negative/equal/positive",stats,"first failure",min(fails,default=None))
print("saved",path)
```
