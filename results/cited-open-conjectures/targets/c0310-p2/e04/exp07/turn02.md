```python
import ctypes as C
import subprocess
import tempfile
from pathlib import Path
from math import comb, factorial, prod
from time import perf_counter

native = r"""
#include <gmp.h>
#include <stddef.h>

int samples(int r, const int *cols, unsigned long z, size_t cap, char *out) {
    int N = 0, ok = 1;
    for (int j=0; j<4*r; ++j)
        if (cols[j]+r-1>N) N=cols[j]+r-1;
    mpz_t T[N+1], A[r][r], scale, gcd;
    mpz_inits(scale, gcd, NULL);
    for (int n=0; n<=N; ++n) {
        mpz_init_set_ui(T[n], n%2 ? n/2+1 : 1);
        for (int h=1; h<=n/2; ++h) {
            unsigned long d=n+1-2*h;
            mpz_mul_ui(T[n], T[n], h*(n+1-h)+d*d*z);
        }
    }
    for (int i=0; i<r; ++i)
        for (int j=0; j<r; ++j) mpz_init(A[i][j]);
    for (int p=0; p<4; ++p) {
        mpz_set_ui(scale, 1);
        for (int j=0; j<r; ++j) {
            int v=cols[p*r+j];
            mpz_set(gcd, T[v]);
            for (int i=1; i<r && mpz_cmp_ui(gcd,1)>0; ++i)
                mpz_gcd(gcd, gcd, T[v+i]);
            mpz_mul(scale, scale, gcd);
            for (int i=0; i<r; ++i)
                mpz_divexact(A[i][j], T[v+i], gcd);
        }
        for (int k=0; k<r-1; ++k) {
            if (!mpz_sgn(A[k][k])) {
                int s=k+1;
                while (s<r && !mpz_sgn(A[s][k])) ++s;
                if (s==r) { mpz_set_ui(scale,0); break; }
                for (int j=k; j<r; ++j) mpz_swap(A[k][j], A[s][j]);
                mpz_neg(scale,scale);
            }
            for (int i=k+1; i<r; ++i) for (int j=k+1; j<r; ++j) {
                mpz_mul(A[i][j], A[i][j], A[k][k]);
                mpz_submul(A[i][j], A[i][k], A[k][j]);
                if (k) mpz_divexact(A[i][j], A[i][j], A[k-1][k-1]);
            }
        }
        mpz_mul(scale,scale,A[r-1][r-1]);
        if (mpz_sizeinbase(scale,16)+2>cap) { ok=0; break; }
        mpz_get_str(out+p*cap,16,scale);
    }
    for (int i=0; i<r; ++i)
        for (int j=0; j<r; ++j) mpz_clear(A[i][j]);
    for (int n=0; n<=N; ++n) mpz_clear(T[n]);
    mpz_clears(scale,gcd,NULL);
    return ok;
}
"""

def interpolate(y):
    d, fac = [], 1
    for i in range(len(y)):
        fac *= max(i, 1)
        q, rem = divmod(y[0], fac)
        assert not rem
        d.append(q)
        y = [v-u for u,v in zip(y,y[1:])]
    pol = []
    for i in reversed(range(len(d))):
        pol = [u-i*v for u,v in zip([d[i]]+pol, pol+[0])]
    return pol

def det(A):
    r, sign, prev = len(A), 1, 1
    for k in range(r-1):
        if not A[k][k]:
            s = next((s for s in range(k+1,r) if A[s][k]), None)
            if s is None:
                return 0
            A[k],A[s] = A[s],A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k+1,r):
            x = A[i][k]
            for j in range(k+1,r):
                A[i][j] = (pivot*A[i][j]-x*A[k][j])//prev
        prev = pivot
    return sign*A[-1][-1]

def floor_log_ratio(a,b):
    if not a:
        return None
    e = a.bit_length()-b.bit_length()
    return e - ((a << max(0,-e)) < (b << max(0,e)))

def run(samples, m, g):
    start = perf_counter()
    r = 4*m
    Js = [[2*(m+v+g*(v>=2*m))+(p<=v<p+m) for v in range(r)]
          for p in range(0,r,m)]
    D = sum(range(r))+sum(Js[0])
    K = (D-m)//2
    assert D==2*K+m and all(sum(range(r))+sum(J)==D for J in Js)
    js = (C.c_int*(4*r))(*(j for J in Js for j in J))
    N = r-1+max(map(max,Js))
    cap = 8+(factorial(r).bit_length()+r*(N+1)*((N+1)**2*(K+1)).bit_length())//4
    buf = C.create_string_buffer(4*cap)
    grid = [[] for _ in Js]
    for z in range(K+1):
        assert samples(r,js,z,cap,buf)==1
        for p in range(4):
            grid[p].append(int(C.string_at(C.addressof(buf)+p*cap),16))
    bands, top, top_exp, neg_exp = [], [], [], []
    for p,(J,y) in enumerate(zip(Js,grid)):
        G = interpolate(y)
        assert G[0] == prod(map(factorial,J))*prod(b-a for v,b in enumerate(J) for a in J[:v])
        assert sum(q << (D-2*h) for h,q in enumerate(G)) == det(
            [[(i+j+1)**(i+j) for j in J] for i in range(r)])
        top.append((G[-1]>0)-(G[-1]<0))
        B = []
        for k in range(K,D//2+1):
            terms = [q*comb(D-2*h,k-h) for h,q in enumerate(G)]
            c = sum(terms)
            B.append(c)
            if c<=0:
                print("NONPOSITIVE m,g,p,I,J,D,k,c:",m,g,p*m,list(range(r)),J,D,k,c,flush=True)
            else:
                for acc,num in ((top_exp,abs(terms[-1])),(neg_exp,-sum(t for t in terms if t<0))):
                    e = floor_log_ratio(num,c)
                    if e is not None:
                        acc.append(e)
        bands.append(B)
        if (m,g,p)==(6,24,0):
            s = str(B[0])
            print("largest-gap p=0 c_K: digits, first 20, last 20:",
                  len(s),s[:20],s[-20:],flush=True)
    ranks = [tuple(i*m for i in sorted(range(4),key=cs.__getitem__)) for cs in zip(*bands)]
    print("m,g,D,K",m,g,D,K,
          "c signs (+,0,-)",[sum((c>0)-(c<0)==s for B in bands for c in B) for s in (1,0,-1)],
          "gamma_K signs",top,"p in increasing c order by k",ranks,
          "strict placements",all(len(set(cs))==4 for cs in zip(*bands)),
          "strict increase to middle",all(all(a<b for a,b in zip(B,B[1:])) for B in bands),
          "max floor_log2(|top term|/c), max floor_log2(total negative magnitude/c)",
          max(top_exp,default=None),max(neg_exp,default=None),
          "seconds",round(perf_counter()-start,2),flush=True)

with tempfile.TemporaryDirectory() as td:
    src,lib = Path(td)/"samples.c",Path(td)/"samples.so"
    src.write_text(native)
    subprocess.run(["cc","-std=c99","-O3","-shared","-fPIC",str(src),"-lgmp","-o",str(lib)],check=True)
    dll = C.CDLL(str(lib))
    samples = dll.samples
    samples.argtypes = [C.c_int,C.POINTER(C.c_int),C.c_ulong,C.c_size_t,C.POINTER(C.c_char)]
    samples.restype = C.c_int
    for m in (2,3,4,6):
        for g in (0,m,4*m):
            run(samples,m,g)
```
