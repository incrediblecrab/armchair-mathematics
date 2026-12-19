```python
from math import comb, prod
from pathlib import Path
from shutil import which
from subprocess import run, check_output
from tempfile import TemporaryDirectory
from time import monotonic
from sympy import isprime

# Test the FULL conjecture at the ell=11 prefix realization, not just rows 0..10.
p = 1825903271
m = (p - 1)//2
assert isprime(p)
source = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <inttypes.h>
typedef uint64_t U;
#define P UINT64_C(1825903271)
#define B 8192
static U power(U a, U n) {
    U v = 1;
    for (; n; n >>= 1, a = a*a % P)
        if (n & 1) v = v*a % P;
    return v;
}
int main(int argc, char **argv) {
    if (argc != 4) return 1;
    U c = strtoull(argv[1], 0, 10), R = strtoull(argv[2], 0, 10);
    U a = 1, z = 1, num = 1, den = 1, fac = 1, hit = 0;
    if (argv[3][0] == 'A') {
        for (U r = 1; r < R; ++r) {
            U L = (2*r+1) * ((r & 1) ? c : 1) % P;
            U t = (L*z + (P-r*r%P)*a) % P;
            a = z; z = t;
            if (!z) { hit = r+1; break; }
            fac = fac*(r+1) % P;
            den = den*fac % P;
            num = num*z % P;
        }
    } else {
        /* Direct normalized Q recurrence. Batch-invert the row indices. */
        U prefix[B+1], inverse[B];
        for (U lo = 2; lo <= R && !hit; lo += B) {
            U n = R-lo+1 < B ? R-lo+1 : B;
            prefix[0] = 1;
            for (U i = 0; i < n; ++i) prefix[i+1] = prefix[i]*(lo+i) % P;
            U v = power(prefix[n], P-2);
            for (U i = n; i-- > 0;) {
                inverse[i] = v*prefix[i] % P;
                v = v*(lo+i) % P;
            }
            for (U i = 0; i < n; ++i) {
                U r = lo+i-1, L = (2*r+1) * ((r & 1) ? c : 1) % P;
                U t = ((L*z + (P-r)*a) % P)*inverse[i] % P;
                a = z; z = t;
                if (!z) { hit = r+1; break; }
                num = num*z % P;
            }
        }
    }
    printf("%" PRIu64 " %" PRIu64 "\n", hit, hit ? 0 : num*power(den,P-2)%P);
    return 0;
}
"""

def exact_short(c, R):
    vals = []
    for r in range(R+1):
        v = sum((-1)**k * comb(r,k) * comb(2*r-2*k,r) * pow(c,r//2-k,p)
                for k in range(r//2+1)) * pow(2,-r,p) % p
        if not v:
            return r, 0
        vals.append(v)
    return 0, prod(vals) % p

with TemporaryDirectory() as tmp:
    cc = which("cc") or which("gcc") or which("clang")
    if not cc:
        print("No native compiler available for the 912951635-row witness search.")
    else:
        src, exe = Path(tmp)/"witness.c", Path(tmp)/"witness"
        src.write_text(source)
        run([cc, "-O3", "-std=c99", str(src), "-o", str(exe)], check=True)
        def evaluate(c, R, mode):
            return tuple(map(int, check_output([str(exe), str(c), str(R), mode]).split()))
        for c in (11, 1225401239, 97446614, 1585782388):
            assert exact_short(c, 64) == evaluate(c, 64, "A") == evaluate(c, 64, "Q")
        start = monotonic()
        trials = 0
        for c in range(2, p):
            if pow(c, m, p) != p-1:
                continue
            trials += 1
            hit, value = evaluate(c, m, "A")
            if not hit:
                print("Full witness: p, m, c, c^m mod p, product(Q_0..Q_m) mod p:",
                      p, m, c, pow(c,m,p), value, flush=True)
                assert value and evaluate(c, m, "Q") == (0, value)
                print("Normalized recurrence independently verified the full product;",
                      "nonresidues tried:", trials, flush=True)
                break
            print("Rejected nonresidue, exact first vanishing row:", c, hit, flush=True)
            if trials == 32 or monotonic()-start > 210:
                print("Trial limit reached; no conclusion for the full range at this prime.")
                break
```
