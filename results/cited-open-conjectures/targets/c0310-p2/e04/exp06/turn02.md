```python
from math import comb, factorial, gcd, prod
from functools import reduce
from ctypes import CDLL, POINTER, c_char_p, c_int, create_string_buffer
from ctypes.util import find_library
from shutil import which
from subprocess import run, PIPE
from tempfile import TemporaryDirectory
from pathlib import Path
from time import monotonic

# Pair the h and n+1-h factors: their gamma polynomial in z=t/(1+t)^2
# is h*(n+1-h) + (n+1-2*h)^2*z. An unpaired middle factor is constant.
def setup(N, J):
    indices = sorted({i+j for i in range(N) for j in J})
    factors = {n: [(h*(n+1-h), (n+1-2*h)**2)
                   for h in range(1, n//2+1)] for n in indices}
    mid = {n: (n+1)//2 if n%2 else 1 for n in indices}
    diag = [i+j for i,j in enumerate(J)]
    edge = prod(factorial(j) for j in J)*prod(j-k for i,j in enumerate(J) for k in J[:i])
    L0 = prod(factorial(n) for n in diag)
    return factors, mid, diag, edge, L0

csrc = r"""
#include <gmp.h>
void dethex(int n, const char **s, char *out) {
    mpz_t a[n*n], tmp, prev;
    mpz_inits(tmp,prev,NULL);
    mpz_set_ui(prev,1);
    for(int k=0;k<n*n;k++) mpz_init_set_str(a[k],s[k],16);
    int sign=1;
    for(int k=0;k<n-1;k++) {
        if(!mpz_sgn(a[k*n+k])) {
            int p=k+1;
            while(p<n && !mpz_sgn(a[p*n+k])) p++;
            if(p==n) {sign=0;break;}
            for(int j=k;j<n;j++) mpz_swap(a[k*n+j],a[p*n+j]);
            sign=-sign;
        }
        for(int i=k+1;i<n;i++) for(int j=k+1;j<n;j++) {
            mpz_mul(tmp,a[k*n+k],a[i*n+j]);
            mpz_submul(tmp,a[i*n+k],a[k*n+j]);
            if(k) mpz_divexact(tmp,tmp,prev);
            mpz_swap(a[i*n+j],tmp);
        }
        mpz_set(prev,a[k*n+k]);
    }
    mpz_mul_si(tmp,a[n*n-1],sign);
    mpz_get_str(out,16,tmp);
    for(int k=0;k<n*n;k++) mpz_clear(a[k]);
    mpz_clears(tmp,prev,NULL);
}
"""
work = TemporaryDirectory()
lib = None
cc = which("cc") or which("gcc")
if cc:
    so = str(Path(work.name)/"minor.so")
    cp = run([cc,"-O2","-shared","-fPIC","-x","c","-","-o",so,"-lgmp"],
             input=csrc.encode(),stdout=PIPE,stderr=PIPE)
    if not cp.returncode:
        lib = CDLL(so)
        lib.dethex.argtypes = [c_int, POINTER(c_char_p), c_char_p]
        lib.dethex.restype = None
    else:
        print("Native determinant unavailable:", cp.stderr.decode()[:250], flush=True)

def determinant(A):
    r = len(A)
    if lib is not None:
        flat = [format(x,"x").encode() for row in A for x in row]
        bits = factorial(r).bit_length()+sum(max(abs(x).bit_length() for x in row) for row in A)
        buf = create_string_buffer(bits//4+5)
        lib.dethex(r,(c_char_p*len(flat))(*flat),buf)
        return int(buf.value,16)
    sign, prev = 1, 1
    for i in range(r-1):
        p = next((p for p in range(i,r) if A[p][i]), None)
        if p is None: return 0
        if p != i:
            A[p], A[i] = A[i], A[p]
            sign = -sign
        pivot = A[i][i]
        for j in range(i+1,r):
            v = A[j][i]
            A[j][i+1:] = [(pivot*a-v*b)//prev for a,b in zip(A[j][i+1:],A[i][i+1:])]
        prev = pivot
    return sign*A[-1][-1]

def interpolate(values):
    newton, fact = [], 1
    while values:
        q, rem = divmod(values[0],fact)
        assert not rem
        newton.append(q)
        fact *= len(newton)
        values = [b-a for a,b in zip(values,values[1:])]
    p = [newton[-1]]
    for i in range(len(newton)-2,-1,-1):
        p = [newton[i]-i*p[0]]+[a-i*b for a,b in zip(p,p[1:])]+[p[-1]]
    return p

def test(N,J):
    start = monotonic()
    factors,mid,diag,edge,L0 = setup(N,J)
    D = sum(diag)
    d = D//2
    def evalH(z):
        f = {n:mid[n]*prod(b+s*z for b,s in pairs) for n,pairs in factors.items()}
        cols = [[f[i+j] for i in range(N)] for j in J]
        scale = [reduce(gcd,col) or 1 for col in cols]
        Fz = prod(scale)*determinant([[x//s for x in col] for col,s in zip(cols,scale)])
        return L0*Fz-edge*prod(f[n] for n in diag)
    g = interpolate([evalH(z) for z in range(d+1)])
    assert g[0] == 0 and sum(x*(-1)**h for h,x in enumerate(g)) == evalH(-1)
    # Independent check at (a,b)=(1,1) using the original factors.
    f1 = {n:(n+1)**n for n in factors}
    H1 = L0*determinant([[f1[i+j] for j in J] for i in range(N)])-edge*prod(f1[n] for n in diag)
    assert sum(x << (D-2*h) for h,x in enumerate(g)) == H1
    B = A = 0
    worst = (1,1,None)
    negB,zeroB,ng = [],[],[]
    for h,x in enumerate(g):
        term = x*comb(D-2*h,d-h)
        B += term
        A += abs(term)
        if x<0: ng.append(h)
        if B<0: negB.append(h)
        if not B: zeroB.append(h)
        if A and (worst[2] is None or B*worst[1]<A*worst[0]):
            worst = (B,A,h)
    if N==3:
        assert B==1436897345349020874328073874213255403017853269442560000
    b,s,j = worst
    loss = s-b
    e = None
    if 0 < loss <= s:
        e = 0
        while loss*10 <= s:
            e += 1
            loss *= 10
    print(dict(N=N,D=D,d=d,ngamma=len(ng),negative_gamma_range=(ng[0],ng[-1]) if ng else None,
               zero_B=zeroB,negative_B=len(negB),first_negative_B=negB[:1],
               worst_j=j,floor_1e9_Bj_over_abs=10**9*b//s,
               floor_minus_log10_relative_loss=e,
               seconds=round(monotonic()-start,2)),flush=True)
    if negB or len(zeroB)>1:
        H = [sum(g[h]*comb(D-2*h,k-h) for h in range(k+1)) for k in range(d+1)]
        print("nonpositive interior H:",[k for k in range(1,d+1) if H[k]<=0][:20],flush=True)
        if min(H)<0:
            L = [1]
            for n in diag:
                for h in range(1,n+1):
                    q=n+1-h
                    L=[q*L[0]]+[h*a+q*b for a,b in zip(L,L[1:])]+[h*L[-1]]
            for k,v in enumerate(H):
                c,rem=divmod(v+edge*L[k],L0)
                assert not rem
                if c<=0:
                    print("MONOMIAL",tuple(range(N)),J,k,D-k,c,flush=True)
    return monotonic()-start

print("Native GMP determinant:",lib is not None,flush=True)
begin=monotonic()
for N in (3,15,18,21,24,27,30):
    J=[N+i+N*(i>=N//3)+3*N*(i>=2*N//3) for i in range(N)]
    elapsed=test(N,J)
    if monotonic()-begin+elapsed*(2+(3/N))*1.6>260 or (lib is None and N>=18):
        break
work.cleanup()
```
