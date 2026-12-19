```python
from math import factorial, gcd, comb
from time import monotonic
import ctypes as C
from ctypes.util import find_library
import sys

# Regenerate and certify in the same process: no files need to persist.
S, D = 520, 128
L = 2*S
fac = [1]
for i in range(1,L+1):
    fac.append(i*fac[-1])
b = fac[S].bit_length()
while gcd((1 << b)-1, fac[L]) != 1:
    b += 1
p = (1 << b)-1
assert p > fac[S]
def red(x):
    x = (x & p) + (x >> b)
    x = (x & p) + (x >> b)
    return x-p if x >= p else x

lib = C.CDLL(find_library("gmp"))
assert sys.byteorder == "little" and C.c_int.in_dll(lib,"__gmp_bits_per_limb").value == 64
gm, gs = lib.__gmpn_mul, lib.__gmpn_sqr
gm.argtypes = [C.c_void_p,C.c_char_p,C.c_long,C.c_char_p,C.c_long]
gm.restype = C.c_ulong
gs.argtypes = [C.c_void_p,C.c_char_p,C.c_long]
gs.restype = None
bs = 8*((2*b + (L+1).bit_length() + 63)//64)
def mul(x,y,n):
    if n <= 0 or not x or not y:
        return []
    nx,ny = min(len(x),n),min(len(y),n)
    nz = min(n,nx+ny-1)
    if nx*ny <= 32:
        return [red(sum(x[i]*y[j-i] for i in range(max(0,j-ny+1),min(nx,j+1))))
                for j in range(nz)]
    a = b"".join(v.to_bytes(bs,"little") for v in x[:nx])
    out = C.create_string_buffer((nx+ny)*bs)
    if x is y:
        gs(out,a,nx*(bs//8))
    else:
        c = b"".join(v.to_bytes(bs,"little") for v in y[:ny])
        if nx < ny:
            nx,ny,a,c = ny,nx,c,a
        gm(out,a,nx*(bs//8),c,ny*(bs//8))
    z = memoryview(out).cast("B")
    return [red(int.from_bytes(z[i:i+bs],"little")) for i in range(0,nz*bs,bs)]

expz = [0]*(L+1)
expz[-1] = pow(fac[L],-1,p)
for i in range(L,0,-1):
    expz[i-1] = red(i*expz[i])
scale = [red((v%p)**2) for v in fac[:S+1]]
prev = [v if i%2==0 else p-v for i,v in enumerate(expz)]
g = mul(prev,[red(v*v) for v in expz],L+1)
def next_g(k,prev,g):
    T = len(g)-1
    u = g[k+1:]
    v = [red(i*x) for i,x in enumerate(u)]
    vv = [red(i*x) for i,x in enumerate(v)]
    r = [0]*T
    for d in range(k,T):
        r[d] = 2*g[d] + (d+1)**2*g[d+1] - prev[d]
    for off,sign,x,y in ((2*k+2,1,u,u),(2*k+1,1,u,vv),(2*k+1,-1,v,v)):
        for i,z in enumerate(mul(x,y,T-off),off):
            r[i] += sign*z
    r = [x%p for x in r]
    assert not any(r[:k+2])
    c = prev[k:]
    def solve(lo,hi):
        if hi-lo <= k:
            return
        mid = (lo+hi)//2
        solve(lo,mid)
        z = mul(r[lo:mid],c,hi-lo-k)
        for i in range(max(mid,lo+k),hi):
            a = r[i]-z[i-lo-k]
            r[i] = a+p if a<0 else a
        solve(mid,hi)
    solve(k+2,T)
    r[0] = 1
    return r

start = monotonic()
cols = [[1]+[0]*S,[0]+[1]*S]
lastF = [1]*(S+1)
for k in range(1,S):
    new = next_g(k,prev,g)
    j = k+1
    off = j+1
    z = mul(new[off:],expz,S-off+1)
    F = fac[:min(S+1,off)]
    for s in range(off,S+1):
        F.append(red(((expz[s]+z[s-off])%p)*scale[s]))
    col = [v-lastF[s] for s,v in enumerate(F)]
    assert len(col)==S+1 and not any(col[:j]) and col[j]==1 and min(col[j:])>0
    if j==2:
        assert all(F[s]==comb(2*s,s)//(s+1) for s in range(S+1))
    cols.append(col)
    lastF,prev,g = F,g,new
    if j%128==0:
        print("width",j,"seconds",round(monotonic()-start,1),flush=True)
assert all(sum(cols[j][s] for j in range(s+1))==fac[s] for s in range(S+1))
def q(s,j):
    return cols[j][s+1]-cols[j-1][s] if 1<=j<=s else 0
def direct(kind,d,w):
    s = w+d
    if kind=="size":
        return q(s+1,w)*cols[w][s] - q(s,w)*cols[w][s+1]
    if kind=="width":
        return q(s,w+1)*cols[w][s] - q(s,w)*cols[w+1][s]
    return cols[w][s]*cols[w+1][s+1] - cols[w+1][s]*cols[w][s+1]
def index(x):
    return 1+(x>0)-(x<0)
kinds = ("size","width","TP2")
fail = None
for kind in kinds:
    counts = [0,0,0]
    ties = []
    for s in range(1,S-(kind=="size")):
        for j in range(1,s+(kind=="size")):
            v = direct(kind,s-j,j)
            counts[index(v)] += 1
            if v==0 and j!=1:
                ties.append((s,j))
            if v<0:
                obj = (s,j,kind,v)
                if fail is None or obj<fail:
                    fail = obj
    print("complete rows",S,kind,"[negative,equal,positive]",counts,
          "ties off width 1",ties[:8],flush=True)

if fail is not None:
    s,j,kind,v = fail
    print("first failure",fail)
    n = s+1 if s+2<=S else s
    s = n-1
    for t in (2*j,2*j+1,2*j+2):
        pairs = []
        for i in range(max(1,t-n),t//2+1):
            k = t-i
            z = cols[i][s]*q(n,k)-q(s,i)*cols[k][n]
            if i!=k:
                z += cols[k][s]*q(n,i)-q(s,k)*cols[i][n]
            pairs.append((i,k,z))
        A = sum(cols[i][s]*cols[t-i][n+1] for i in range(max(1,t-n-1),min(s,t-1)+1))
        B = sum(cols[i][s+1]*cols[t-i][n] for i in range(max(1,t-n),min(s+1,t-1)+1))
        assert A-B==sum(z for i,k,z in pairs)
        print("m,n,t",s+1,n,t,"negative reversed pairs",[x for x in pairs if x[2]<0],"A,B",A,B)
else:
    # Hook polynomial H_r(w)=h_w(w+r); leading coefficient 1/r!.
    # At w=r-1 the only inadmissible tail is (r), whose hook product is zero.
    W = 5*D+8
    H = []
    for r in range(D+3):
        a = max(1,r-1)
        vals = [cols[w][w+r] for w in range(a,a+2*r+1)]
        line = vals
        right = []
        while line:
            right.append(line[-1])
            line = [y-x for x,y in zip(line,line[1:])]
        assert right[-1]==fac[2*r]//fac[r]
        while a+len(vals)<=W:
            for k in range(2*r-1,-1,-1):
                right[k] += right[k+1]
            vals.append(right[0])
        H.append([None]*a+vals)
        assert all(H[r][w]==cols[w][w+r] for w in range(a,min(W,S-r)+1))

    def U(d,w):
        return H[d+1][w]-H[d+1][w-1]
    def margin(kind,d,w):
        if kind=="size":
            return U(d+1,w)*H[d][w] - U(d,w)*H[d+1][w]
        if kind=="width":
            return U(d-1,w+1)*H[d][w] - U(d,w)*H[d-1][w+1]
        return H[d][w]*H[d][w+1] - H[d-1][w+1]*H[d+1][w]
    for kind in kinds:
        counts,small = [0,0,0],[0,0,0]
        bad = []
        degrees = []
        for d in range(0 if kind=="size" else 1,D+1):
            a,deg = {"size":(d+2,4*d+3),"width":(d+1,4*d-1),"TP2":(d,4*d)}[kind]
            line = [margin(kind,d,a+i) for i in range(deg+2)]
            newton = []
            while line:
                newton.append(line[0])
                line = [y-x for x,y in zip(line,line[1:])]
            assert newton.pop()==0
            assert newton[0]==direct(kind,d,a)
            while newton and newton[-1]==0:
                newton.pop()
            degrees.append((d,len(newton)-1))
            for k,v in enumerate(newton):
                counts[index(v)] += 1
                if v<0:
                    bad.append((d,a,k,v))
            for w in range(1,a):
                v = direct(kind,d,w)
                small[index(v)] += 1
                if v<0:
                    bad.append((d,w,None,v))
            if d<=2:
                print(kind,"d",d,"Newton basis binom(w-%d,k)"%a,newton)
        print(kind,"rays",len(degrees),"coefficients [negative,zero,positive]",counts,
              "below-anchor margins",small,"first problem",bad[:1],
              "degrees",degrees[:4]+degrees[-2:],flush=True)
print("total seconds",round(monotonic()-start,2))
```
