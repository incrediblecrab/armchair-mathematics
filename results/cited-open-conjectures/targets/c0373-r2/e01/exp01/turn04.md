```python
from math import comb, factorial, isqrt
from collections import Counter
from ctypes import CDLL, c_int, c_long, c_void_p, create_string_buffer
from ctypes.util import find_library
from sympy import nextprime, integer_nthroot
from time import monotonic
import sys

# To rule out failures at arbitrary depth inside the window, certify entire
# rows. Outside the window, rigorous count bounds suffice for this purpose.
N, K = 1280, 144
ns = range(385, N+1)
M = N+K-1
start = monotonic()
F = [1]
for j in range(1,M+1):
    F.append(F[-1]*j)
p = int(nextprime(max(M,F[N].bit_length())))
mod = (1 << p)-1
def red(x):
    x = (x & mod)+(x >> p)
    x = (x & mod)+(x >> p)
    return x-mod if x >= mod else x

lib = CDLL(find_library("gmp") or "libgmp.so.10")
assert sys.byteorder == "little" and c_int.in_dll(lib,"__gmp_bits_per_limb").value == 64
mul,sqr = lib.__gmpn_mul,lib.__gmpn_sqr
mul.argtypes = [c_void_p,c_void_p,c_long,c_void_p,c_long]
sqr.argtypes = [c_void_p,c_void_p,c_long]
sqr.restype = None
W = 8*((2*p+(M+1).bit_length()+63)//64)
def conv(a,b,m):
    same = a is b
    a = a[:m]
    b = a if same else b[:m]
    if len(a) < len(b):
        a,b = b,a
    A = b"".join(z.to_bytes(W,"little") for z in a)
    out = create_string_buffer(W*(len(a)+len(b)))
    if same:
        sqr(out,A,len(A)//8)
    else:
        B = b"".join(z.to_bytes(W,"little") for z in b)
        mul(out,A,len(A)//8,B,len(B)//8)
    v = memoryview(out).cast("B")
    lim = min(m,len(a)+len(b)-1)
    return [red(int.from_bytes(v[i*W:(i+1)*W],"little")) for i in range(lim)] + [0]*(m-lim)

ivf = [0]*(M+1)
ivf[M] = pow(F[M],-1,mod)
for j in range(M,0,-1):
    ivf[j-1] = red(ivf[j]*j)
negexp = [v if j%2==0 else (-v)%mod for j,v in enumerate(ivf)]
def inv_series(a,r,m):
    g = negexp[:r]
    while len(g) < m:
        t = len(g)
        u = min(2*t,m)
        corr = conv(conv(a,g,u)[t:],g,u-t)
        g.extend(mod-z if z else 0 for z in corr)
    return g

prev,cur = [1]+[0]*M,[red(v*v) for v in ivf]
scale = {n:red(F[n]*F[n]) for n in ns}
rows = {n:[0,1] for n in ns}
for r in range(1,K):
    m = len(cur)-1
    der = [red(j*cur[j]) for j in range(1,m+1)]
    a = conv(cur,[red(j*der[j-1]) for j in range(1,m+1)],m)
    a[1:] = [(x-y)%mod for x,y in zip(a[1:],conv(der,der,m-1))]
    nxt = a if r==1 else conv(a,inv_series(prev,r,m),m)
    assert nxt[:r+2] == ivf[:r+2]
    for n in ns:
        z = red(((nxt[n]-cur[n])%mod)*scale[n])
        assert 0 < z <= F[n]
        rows[n].append(z)
    if r==1:
        assert all(rows[n][2] == comb(2*n,n)//(n+1)-1 for n in ns)
    prev,cur = cur,nxt
    if r%40==0 or r+1==K:
        print("Exact counts through k",r+1,"seconds",round(monotonic()-start,1),flush=True)

# A[n,k] counts permutations with the Bessel particle at k-1.
# Its signed Bessel coefficients T[m,k]=(-1)^(m-k) C(2m-1,m-k)
# satisfy T[m+1,k]=T[m,k-1]-2T[m,k]+T[m,k+1].
# After multiplication by exp(s), the recurrence becomes the one below.
# A[n,0]=n!-A[n,1] by symmetry of complementary particle sites.
def direct_occ(n,k):
    return sum((-1)**(m-k)*comb(n,m)**2*F[n-m]*comb(2*m-1,m-k)
               for m in range(k,n+1))

# If A counts a permutation not counted by P, then lambda_2 >= k+1.
# By Greene, a union of two increasing subsequences has >= 2k+2 terms.
# For m=2k+2, there are <=4^m permutations of m letters covered by two
# increasing subsequences (color positions and values, then match in order).
# Thus 0 <= A-P <= E[m] = C(n,m)^2 (n-m)! 4^m, or zero when m>n.
def window(n):
    s = 1 << 64
    a = isqrt(n*s*s)
    b = a+(a*a != n*s*s)
    c,e0 = integer_nthroot(n*s**6,6)
    e = c+(not e0)
    lo,hi = -((5*e-2*a)//s),(2*b+2*e)//s
    assert (lo,hi) == (-((5*c-2*b)//s),(2*a+2*c)//s)
    return lo,hi

bits = 224
S = 1 << bits
up = lambda a,b: -((-a)//b)
def packcount(low,high):
    assert 0 < low <= high
    e = max(0,high.bit_length()-bits)
    return low>>e,((high-1)>>e)+1,e
def qinit(x,y,z):
    xl,xh,xe = x
    yl,yh,ye = y
    zl,zh,ze = z
    assert yl>0
    e = bits+xe+ze-2*ye
    return ((xl*zl << max(e,0))//(yh*yh << max(-e,0)),
            up(xh*zh << max(e,0),yl*yl << max(-e,0)))
def box(l,h):
    return l*10**12//S,up(h*10**12,S)

old,occ = [0]*(N+2),[1]+[0]*(N+1)
hist = Counter()
records = {}
ranked = {0:[],4:[]}
for n in range(1,N+1):
    t = n-1
    a,b = 2*t-1,t*t
    new = [0]+[a*occ[k]-b*old[k]+occ[k-1]+occ[k+1]
               for k in range(1,n+1)]+[0]*(N+1-n)
    new[0] = F[n]-new[1]
    old,occ = occ,new
    if n <= 16:
        assert all(occ[k]==direct_occ(n,k) for k in range(1,n+1))
    if n not in ns:
        continue
    E = [F[n]]
    for m in range(n):
        E.append((4*(n-m)*E[-1])//((m+1)**2))
    E.extend([0]*(n+3))
    exact = rows[n]
    assert all(occ[k]-E[2*k+2] <= exact[k] <= occ[k] for k in range(1,K+1))
    counts = [(0,0,0)]+[packcount(z,z) for z in exact[1:]]
    counts.extend(packcount(occ[k]-E[2*k+2],occ[k]) for k in range(K+1,n+1))
    counts.append((0,0,0))
    assert occ[n]==1
    Q = [qinit(x,y,z) for x,y,z in zip(counts,counts[1:],counts[2:])]
    lo,hi = window(n)
    for d in range(13):
        H = max(h for l,h in Q)
        if H >= S:
            k = max(range(n),key=lambda j:Q[j][1])+1
            print("Unresolved interval, NOT a negative certificate:",n,k,d,box(*Q[k-1]),flush=True)
            raise SystemExit
        if d in ranked:
            ranked[d].extend((l,h,n,k) for k,(l,h) in enumerate(Q[lo-1:hi],lo))
        if 8*H <= 3*S:
            hist[d] += 1
            records[n] = (d,box(max(l for l,h in Q),H))
            break
        R = [(0,0)]
        for (al,ah),(l,h),(bl,bh) in zip(Q,Q[1:],Q[2:]):
            R.append((l*l*(S-ah)*(S-bh)//(S*(S-l)**2),
                      up(h*h*(S-al)*(S-bl),S*(S-h)**2)))
        Q = R+[(0,0)]
    else:
        print("No invariant certificate by depth 12:",n,flush=True)
    if n%128==0:
        print("full row through",n,"seconds",round(monotonic()-start,1),flush=True)

print("Rows with all-depth certificates:",len(records),"of",len(ns),
      "histogram:",sorted(hist.items()))
for n in (385,512,768,1024,1152,1280):
    print("n, (first invariant depth, max q bounds in units 10^-12):",n,records.get(n))
for d,sites in ranked.items():
    l,h,n,k = max(sites,key=lambda x:x[0])
    unique = all(H<l for L,H,i,j in sites if (i,j)!=(n,k))
    print("Window depth, site count, minimum at, unique, margin bounds / 10^12:",
          d+1,len(sites),(n,k),unique,box(S-h,S-l))
```
