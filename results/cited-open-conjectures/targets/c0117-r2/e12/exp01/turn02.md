```python
import ctypes as C
import math
import os
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from sympy import prevprime

# Compute each Gessel determinant independently, with no loss of Taylor
# precision as width increases. For A=exp(-z)F_k and S=-z A'/A, the
# hard-edge Bessel sigma equation, in the variable z, is
# (z S'')^2 + 4 S'(S-z S')(S'-1) - k^2 (S')^2 = 0.
# Differentiating and dividing by 2 S'' gives the quadratic recurrence below.
src = r"""
#include <stdint.h>
#include <string.h>
typedef uint32_t U;
typedef uint64_t W;
enum {N=565,K=234};
void run(U p, const int *sizes, int rows, U *out) {
    U inv[N+K+1],fac[N+1],fi[N+1],fi2[N+1];
    inv[1]=1; fac[0]=fi[0]=fi2[0]=1;
    for(int i=2;i<=N+K;i++) inv[i]=p-(W)(p/i)*inv[p%i]%p;
    for(int i=1;i<=N;i++) {
        fac[i]=(W)fac[i-1]*i%p;
        fi[i]=(W)fi[i-1]*inv[i]%p;
        fi2[i]=(W)fi[i]*fi[i]%p;
    }
    for(int k=1;k<=K;k++) {
        U s[N+1], w[N+1], a[N+1];
        int h=k+1;
        s[h]=(W)h*fi2[h]%p;
        w[h]=(W)h*s[h]%p;
        for(int n=h;n<N;n++) {
            int l=n+1;
            W x=0,y=0;
            for(int i=h,j=l-h;i<j;i++,j--) {
                x+=(W)s[i]*s[j];
                y+=(W)w[i]*w[j];
            }
            x*=2; y*=2;
            if(!(l&1) && l/2>=h) {
                x+=(W)s[l/2]*s[l/2];
                y+=(W)w[l/2]*w[l/2];
            }
            W neg=(4ULL*n-2)*s[n]+2ULL*l*(x%p);
            U z=(6*(y%p)+p-neg%p)%p;
            U deninv=(W)inv[l]*inv[n-k]%p*inv[n+k]%p;
            s[l]=(W)z*deninv%p;
            w[l]=(W)l*s[l]%p;
        }
        /* n a[n]=-[z^n]S A; A=1+O(z^h). */
        for(int n=h;n<=N;n++) {
            W z=s[n];
            for(int i=h,j=n-h;j>=h;i++,j--) z+=(W)s[i]*a[j];
            a[n]=(W)(p-z%p)*inv[n]%p;
        }
        for(int r=0;r<rows;r++) {
            int n=sizes[r];
            W z=fi[n];
            for(int i=h;i<=n;i++) z+=(W)a[i]*fi[n-i];
            out[r*K+k-1]=(z%p)*fac[n]%p*fac[n]%p;
        }
    }
}
"""

ts = (41, 43, 45, 47)
sizes = [8] + [12*t+j for t in ts for j in (-1, 0, 1)]
K, N = 234, 565
dims = (C.c_int * len(sizes))(*sizes)
buf = C.c_uint32 * (len(sizes)*K)
bound = math.factorial(N)
primes, product, p = [], 1, 2**27
while product <= bound:
    p = int(prevprime(p))
    primes.append(p)
    product *= p
# All undivided dot products contain at most 565 products < 2^54.
assert N*(primes[0]**2) < 2**64

with tempfile.TemporaryDirectory() as td:
    path = Path(td)
    (path/"coef.c").write_text(src)
    subprocess.run(["cc", "-O3", "-march=native", "-std=c99", "-shared", "-fPIC",
                    str(path/"coef.c"), "-o", str(path/"coef.so")], check=True)
    lib = C.CDLL(str(path/"coef.so"))
    run = lib.run
    run.argtypes = [C.c_uint32, C.POINTER(C.c_int), C.c_int, C.POINTER(C.c_uint32)]
    run.restype = None

    def one(p):
        a = buf()
        run(p, dims, len(sizes), a)
        return a

    vals = [0]*len(buf())
    mod = 1
    with ThreadPoolExecutor(max_workers=min(3, os.cpu_count() or 1)) as ex:
        for idx, (p, residues) in enumerate(zip(primes, ex.map(one, primes)), 1):
            inv = pow(mod, -1, p)
            vals = [u + mod*((inv*(v-u)) % p) for u, v in zip(vals, residues)]
            mod *= p
            if idx == 1 or idx % 40 == 0:
                print("CRT", idx, "/", len(primes), flush=True)

P = {}
for r, n in enumerate(sizes):
    u = [0] + vals[r*K:(r+1)*K]
    assert u[1] == 1 and u[2] == math.comb(2*n, n)//(n+1)
    assert u[-1] <= math.factorial(n) and all(x<=y for x,y in zip(u,u[1:]))
    P[n] = [0]+[y-x for x,y in zip(u,u[1:])]
assert P[8][1:] == [1,1429,14337,17557,6105,841,49,1]+[0]*(K-8)
print("CRT bits", mod.bit_length(), "bound bits", bound.bit_length())

def rect(k, h):
    f, rem = divmod(math.factorial(k*h)*math.prod(math.factorial(j) for j in range(h)),
                    math.prod(math.factorial(k+j) for j in range(h)))
    assert not rem
    return f*f

def conv(a, b, d):
    return sum(P[a][i]*P[b][d-i] for i in range(1,d))

q = 1000000007
print("t s d sign(D) floor(10^12 D/B) exponent mantissa D%q E%q (D+E)%q")
for t in ts:
    s, d = 12*t, 5*t
    ks = [i for i in range(1,d) if s%i==0 and s%(d-i)==0]
    assert ks == [t,2*t,3*t,4*t]
    assert not any((s-1)%i==0 and (s+1)%(d-i)==0 for i in range(1,d))
    E = sum(rect(i,s//i)*rect(d-i,s//(d-i)) for i in ks)
    B = conv(s,s,d)
    D = conv(s-1,s+1,d)-B
    R = D+E
    e, mant = None, None
    if D:
        e = len(str(abs(D)))-len(str(E))
        if abs(D)*10**max(-e,0) < E*10**max(e,0):
            e -= 1
        mant = abs(D)*10**(max(-e,0)+3)//(E*10**max(e,0))
        assert 1000 <= mant < 10000
    print(t,s,d,(D>0)-(D<0),10**12*D//B,e,mant,D%q,E%q,R%q)
    if R < E:
        print("COUNTEREXAMPLE m=n=",s,"d=",d,"D=",D)
```
