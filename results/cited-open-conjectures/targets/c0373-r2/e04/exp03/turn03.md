```python
import ctypes as ct
import ctypes.util
import math
import subprocess
import tempfile
from pathlib import Path

import numpy as np
from sympy import isprime

ns = (4096, 4112, 4128, 4144)
K = 154
windows = [((112, 113), 5), ((144, 145), 8)]
sites = sorted({i for ks, T in windows for k in ks for i in range(k-T-1, k+T+2)})
bound = math.factorial(max(ns))
primes, modulus = [], 1
for p in range(2**23-255, 2*max(ns), -256):
    if isprime(p):
        primes.append(p)
        modulus *= p
        if modulus > bound:
            break
assert modulus > bound

# The previous sandbox may not persist. Rebuild the Gessel residues if needed.
cache = Path("/tmp/gessel-flanks-ajusvccb/phase.dat")
src = r'''
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <vector>
using namespace std;
constexpr int B=128,F=2*B;
using V=array<double,F>;
struct Ring {
    int p,rev[F]; double ip,tw[2][F],scale;
    double red(double x) const {return x-nearbyint(x*ip)*p;}
    int pw(long long a,int b) const {
        long long s=1;
        for(;b;b>>=1,a=a*a%p) if(b&1)s=s*a%p;
        return s;
    }
    Ring(int p):p(p),ip(1./p) {
        int g=2; while(pw(g,(p-1)/2)==1)++g;
        int root=pw(g,(p-1)/F);
        for(int i=0;i<F;i++){
            int t=i,r=0; for(int z=F;z>1;z/=2){r=2*r+(t&1);t/=2;} rev[i]=r;
        }
        for(int s=0;s<2;s++) for(int h=1;h<F;h*=2) for(int j=0;j<h;j++)
            tw[s][h+j]=red(pw(root,(s?F-j*F/(2*h):j*F/(2*h))));
        scale=red(pw(F,p-2));
    }
    void fft(V& a,int s) const {
        for(int i=0;i<F;i++)if(i<rev[i])swap(a[i],a[rev[i]]);
        for(int h=1;h<F;h*=2) for(int l=0;l<F;l+=2*h){
            #pragma GCC ivdep
            for(int j=0;j<h;j++){
                double u=a[l+j],v=red(a[l+h+j]*tw[s][h+j]);
                a[l+j]=u+v;a[l+h+j]=u-v;
            }
        }
        for(double& x:a)x=red(s?x*scale:x);
    }
};
void run(int prime){
    const int ns[]={4096,4112,4128,4144},K=154,nb=(4144+K+B)/B,N=B*nb;
    Ring R(prime);
    if(prime<=2*4144 || (prime-1)%F ||
       max(3*nb,B+2)*pow(prime*.5+2,2)>pow(2.,52)) __builtin_abort();
    vector<double> fac(N+1,1),prev(N),cur(N),q(N);
    for(int i=1;i<=N;i++)fac[i]=R.red(i*fac[i-1]);
    double f=R.pw((int(fac[N])+prime)%prime,prime-2);
    for(int i=N;i>=0;i--){if(i<N)cur[i]=R.red(f*f);f=R.red(i*f);}
    prev[0]=1;
    vector<V> old(nb),C(nb),A(nb),D(nb),Q(nb);
    old[0].fill(1);
    int last[4]={}; printf("%d",prime);
    for(int k=1;k<=K;k++){
        for(int t=0;t<4;t++){
            int n=ns[t],u=int(R.red(R.red(cur[n]*fac[n])*fac[n]));
            printf(" %d",(u-last[t]+2*prime)%prime);last[t]=u;
        }
        if(k==K)break;
        for(int b=0;b<nb;b++){
            for(int j=0;j<B;j++){
                int i=b*B+j;double c=cur[i],d=R.red(i*c);
                C[b][j]=c;D[b][j]=d;A[b][j]=R.red(i*d);
            }
            fill(C[b].begin()+B,C[b].end(),0);
            fill(D[b].begin()+B,D[b].end(),0);
            fill(A[b].begin()+B,A[b].end(),0);
            R.fft(C[b],0);R.fft(D[b],0);R.fft(A[b],0);
        }
        array<double,B> carry{};
        for(int b=0;b<nb;b++){
            V g{};
            for(int i=0;i<=b;i++){
                int j=b-i;
                for(int v=0;v<F;v++)g[v]+=C[i][v]*A[j][v]-D[i][v]*D[j][v];
                if(i)for(int v=0;v<F;v++)g[v]-=old[i][v]*Q[j][v];
            }
            for(double& x:g)x=R.red(x);
            R.fft(g,1);
            for(int j=0;j<B;j++)g[j]+=carry[j];
            for(int j=0;j<B;j++){
                double v=R.red(g[j]);q[b*B+j]=Q[b][j]=v;
                for(int h=1;h<B;h++)g[j+h]-=prev[h]*v;
            }
            for(int j=0;j<B;j++)carry[j]=R.red(g[B+j]);
            fill(Q[b].begin()+B,Q[b].end(),0);R.fft(Q[b],0);
        }
        if(q[0]!=0||q[1]!=1)__builtin_abort();
        old.swap(C);prev.swap(cur);
        copy(q.begin()+1,q.end(),cur.begin());cur.back()=0;
    }
    puts("");
}
int main(){int p;while(scanf("%d",&p)==1)run(p);}
'''
if cache.is_file():
    raw = cache.read_bytes()
else:
    with tempfile.TemporaryDirectory(prefix="matched-flanks-") as tmp:
        w = Path(tmp)
        (w/"g.cc").write_text(src)
        subprocess.run(["c++", "-std=c++17", "-O3", "-march=native", "-fno-math-errno",
                        str(w/"g.cc"), "-o", str(w/"g")], check=True)
        raw = subprocess.check_output([str(w/"g")], input=" ".join(map(str, primes)).encode())
lines = raw.splitlines()
assert len(lines) == len(primes)
M = 1
counts = {n: dict.fromkeys(sites, 0) for n in ns}
for expected, line in zip(primes, lines):
    p, *v = map(int, line.split())
    assert p == expected and len(v) == 4*K
    h = pow(M, -1, p)
    for t, n in enumerate(ns):
        row = counts[n]
        for k in sites:
            a = row[k]
            row[k] = a + M*((v[4*(k-1)+t]-a)*h % p)
    M *= p
assert M == modulus
for n, row in counts.items():
    assert min(row.values()) > 0 and sum(row.values()) <= math.factorial(n)
print("lifted", len(ns)*len(sites), "counts;", len(primes), "primes;",
      "first/last", primes[0], primes[-1], "modulus bits", M.bit_length(), flush=True)

# Check every lifted stencil entry at an unused prime, without block transforms.
p = 65537
assert p not in primes
N = max(ns)+K
facts = [1]
for i in range(1, N+1):
    facts.append(facts[-1]*i % p)
prev = np.zeros(N+1, dtype=np.int64)
prev[0] = 1
cur = np.array([pow(x*x, -1, p) for x in facts], dtype=np.int64)
ix = np.arange(N+1, dtype=np.int64)
last = dict.fromkeys(ns, 0)
for k in range(1, K+1):
    for n in ns:
        u = int(cur[n])*facts[n]**2 % p
        if k in counts[n]:
            assert (u-last[n]-counts[n][k]) % p == 0
        last[n] = u
    if k == K:
        break
    m = len(cur)-1
    i = ix[1:m+1]
    d = i*cur[1:] % p
    rhs = np.convolve(i*d % p, cur[:m])[:m].copy()
    rhs[1:] -= np.convolve(d, d)[:m-1]
    rhs %= p
    rev = prev[:m][::-1].copy()
    q = np.empty(m, dtype=np.int64)
    for h in range(m):
        q[h] = (rhs[h] - q[:h] @ rev[m-1-h:m-1]) % p
    prev, cur = cur, q
print("independent residue check passed for every lifted count", flush=True)

# GMP keeps the actual integer L iterates, not rounded ratio iterates.
gmp = ct.CDLL(ctypes.util.find_library("gmp"))
class Z(ct.Structure):
    _fields_ = [("alloc", ct.c_int), ("size", ct.c_int), ("limbs", ct.c_void_p)]
P = ct.POINTER(Z)
U = ct.c_ulong
def bind(name, args, restype=None):
    f = getattr(gmp, "__gmpz_"+name)
    f.argtypes, f.restype = args, restype
    return f
init = bind("init", [P])
clear = bind("clear", [P])
setstr = bind("set_str", [P, ct.c_char_p, ct.c_int], ct.c_int)
mul = bind("mul", [P, P, P])
submul = bind("submul", [P, P, P])
sub = bind("sub", [P, P, P])
mului = bind("mul_ui", [P, P, U])
divq = bind("fdiv_q", [P, P, P])
getui = bind("get_ui", [P], U)
cmpz = bind("cmp", [P, P], ct.c_int)
ndigits = bind("sizeinbase", [P, ct.c_int], ct.c_size_t)
getstr = bind("get_str", [ct.c_void_p, ct.c_int, P], ct.c_void_p)
def hexval(a):
    s = ct.create_string_buffer(ndigits(a, 16)+3)
    getstr(s, 16, a)
    return s.value.decode()
def check(n, ks, T):
    pool = []
    def new(v=None):
        a = Z()
        init(a)
        pool.append(a)
        if v is not None:
            assert setstr(a, format(v, "x").encode(), 16) == 0
        return a
    lo, hi = min(ks)-T-1, max(ks)+T+1
    A = [new(counts[n][i]) for i in range(lo, hi+1)]
    B = [new() for _ in A]
    num, den, tmp, s, q = (new() for _ in range(5))
    length = len(A)
    hist = {k: [] for k in ks}
    crossed = {}
    try:
        for j in range(T+1):
            for i in range(length):
                if A[i].size <= 0:
                    print("nonpositive integer iterate", n, lo+i, j, "base16", hexval(A[i]), flush=True)
                    raise ArithmeticError
            for k in ks:
                if k in crossed:
                    continue
                i = k-lo
                mul(num, A[i-1], A[i+1])
                mul(den, A[i], A[i])
                if cmpz(num, den) > 0:
                    sub(tmp, den, num)
                    print("negative integer iterate", n, k, j+1, "base16", hexval(tmp), flush=True)
                    raise ArithmeticError
                mului(tmp, num, 10**12)
                divq(q, tmp, den)
                hist[k].append(getui(q))
                mului(tmp, num, 8)
                mului(s, den, 3)
                if cmpz(tmp, s) <= 0:
                    crossed[k] = j
            if len(crossed) == len(ks) or j == T:
                break
            for i in range(1, length-1):
                mul(B[i-1], A[i], A[i])
                submul(B[i-1], A[i-1], A[i+1])
            A, B = B, A
            length -= 2
            lo += 1
        for k in ks:
            print("n k first_cross floors(1e12*q) =", n, k, crossed.get(k), hist[k], flush=True)
    finally:
        for a in pool:
            clear(a)
for n in ns:
    for ks, T in windows:
        check(n, ks, T)
```
