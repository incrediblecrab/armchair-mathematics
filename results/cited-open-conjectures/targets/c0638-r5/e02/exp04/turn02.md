```python
import ctypes
import math
import pathlib
import subprocess
import tempfile
import time
from decimal import Decimal, localcontext
from sympy import primerange

work = pathlib.Path(tempfile.mkdtemp(prefix="lis-pair-", dir=".")).resolve()
src = work / "pair.cpp"
src.write_text(r'''
#include <cstdint>
#include <vector>
using I = int64_t;
using U = uint64_t;

extern "C" void pair_counts(int N, int w, int p, int *out) {
    // All dot products join nonnegative integer residues. The caller
    // enforces N*(p-1)^2 < 2^53, so every product and sum is exact.
    std::vector<int> inv(N+w+1);
    inv[1] = 1;
    for (int j=2; j<=N+w; ++j)
        inv[j] = p - I(p/j)*inv[p%j]%p;
    const int l = w+1;
    I ifac=1;
    for (int j=1; j<=l; ++j) ifac=ifac*inv[j]%p;
    const int seed = ifac*ifac%p*l%p;
    std::vector<double> s(N+1), u(N+1), rs(N+1), ru(N+1), rf(N+1);
    rf[N]=1;
    I fac=1;
    for (int d=1; d<=N; ++d) {
        I v=0;
        if (d==l) v=seed;
        if (d>l) {
            double a=0, b=0;
            const int off=N-d;
            for (int i=l; i<(d+1)/2; ++i) {
                a += s[i]*rs[off+i];
                b += u[i]*ru[off+i];
            }
            U aa=2*U(a), bb=2*U(b);
            if (!(d&1) && d>=2*l) {
                aa += U(s[d/2])*U(s[d/2]);
                bb += U(u[d/2])*U(u[d/2]);
            }
            v=(6*I(bb%p)-2*I(d)*I(aa%p)-(4*I(d)-6)*I(s[d-1]))%p;
            if (v<0) v+=p;
            v=v*inv[d]%p*inv[d-1-w]%p*inv[d-1+w]%p;
        }
        s[d]=rs[N-d]=v;
        u[d]=ru[N-d]=d*v%p;
        double a=0;
        for (int i=l; i<=d; ++i) a += s[i]*rf[N-d+i];
        I f=(I(rf[N-d+1])-I(U(a)%p)+p)*inv[d]%p;
        rf[N-d]=f;
        fac=fac*d%p;
        if (d>=N-1) out[d-(N-1)]=fac*fac%p*f%p;
    }
}
''')
so = work / "pair.so"
subprocess.run(["c++", "-std=c++17", "-O3", "-march=native", "-ffast-math",
                "-shared", "-fPIC", str(src), "-o", str(so)], check=True)
calc = ctypes.CDLL(str(so)).pair_counts
calc.argtypes = [ctypes.c_int]*3 + [ctypes.POINTER(ctypes.c_int)]
calc.restype = None
out = (ctypes.c_int*2)()

def residues(N, widths, p):
    assert N + max(widths) < p and N*(p-1)**2 < 2**53
    ans = []
    for w in widths:
        calc(N, w, p, out)
        ans.extend(out)
    return ans

h8 = [1, 1429, 14337, 17557, 6105, 841, 49, 1]
assert residues(8, range(1,9), 1048573)[1::2] == [sum(h8[:j]) for j in range(1,9)]

m = 4
N = m**6
rows = (N-1, N)
ks = [math.isqrt(4*n) + 3*m for n in rows]
widths = list(range(ks[0]-2, ks[1]+2))
bound = math.factorial(N)
primes = list(reversed(list(primerange(900000, 2**20))))
M, X = 1, [0]*(2*len(widths))
start = time.monotonic()
print("workspace", work, flush=True)
for j, p in enumerate(primes, 1):
    y = residues(N, widths, p)
    q = pow(M, -1, p)
    X = [x + M*(((r-x)*q) % p) for x, r in zip(X,y)]
    M *= p
    if M > bound:
        break
    if time.monotonic()-start > 235:
        break
print("primes", j, "CRT bits", M.bit_length(), "required", bound.bit_length(),
      "seconds", round(time.monotonic()-start, 2), flush=True)
if M <= bound:
    import pickle
    (work/"partial.pkl").write_bytes(pickle.dumps((j, M, X)))
    print("partial CRT only; no sign inferred")
else:
    # A fresh prime is a check, not the justification for reconstruction:
    # each nonnegative cumulative count is at most N! < M.
    p = primes[j]
    assert [x%p for x in X] == residues(N, widths, p)
    import pickle
    (work/"exact4.pkl").write_bytes(pickle.dumps((rows,ks,widths,X)))
    for t,(n,k) in enumerate(zip(rows,ks)):
        A = [X[2*widths.index(w)+t] for w in range(k-2,k+2)]
        assert 0 < A[0] < A[1] < A[2] < A[3] <= math.factorial(n)
        L,B,H = [b-a for a,b in zip(A,A[1:])]
        den = L*H
        D = B*B-den
        with localcontext() as c:
            c.prec = 40
            scaled = Decimal(m*m)*(Decimal(B*B)/Decimal(den)).ln()
        print("n,k", n,k, "sign(D)", (D>0)-(D<0),
              "bits(abs(D))", abs(D).bit_length(), "D mod 10^18", D%10**18,
              "floor(10^20 R)", 10**20*B*B//den, "m^2 C", scaled)
```
