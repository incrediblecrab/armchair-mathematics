```python
from pathlib import Path
import pickle, shutil, subprocess, sys, time
from math import comb, factorial

w = Path("/tmp/lis-branch-tspw7urf")
cc = shutil.which("cc") or shutil.which("gcc")
print("compiler:", cc, flush=True)
src = r"""
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
    if (argc != 3) return 1;
    int k = atoi(argv[1]), N = atoi(argv[2]), J = k*k/4;
    if (k < 1 || k > 24 || N < 0 || N > 30000) return 2;
    mpz_t c[145][25], g[25], acc[145], tmp, den, out, rem;
    mpz_inits(tmp, den, out, rem, NULL);
    for (int j=0; j<=J; ++j) {
        mpz_init(acc[j]);
        for (int h=0; h<=k; ++h) {
            mpz_init(c[j][h]);
            if (gmp_scanf("%Zd", c[j][h]) != 1) return 3;
        }
    }
    for (int h=0; h<=k; ++h) mpz_init_set_ui(g[h], h==0);
    mpz_fac_ui(den, J);
    mpz_mul(den, den, den);
    for (int q=0; q<=N+J; ++q) {
        unsigned long qq = (unsigned long)q*q;
        if (q) for (int h=k; h>=0; --h) {
            if (h<k) {
                mpz_mul_ui(tmp, g[h+1], k-h);
                mpz_divexact_ui(tmp, tmp, q);
            } else mpz_set_ui(tmp, 0);
            if (h) mpz_addmul_ui(tmp, g[h-1], (unsigned long)h*q);
            mpz_set(g[h], tmp);
        }
        for (int j=(q>N ? q-N : 0); j<=J && j<=q; ++j) {
            int s=q-j, i=s%(J+1);
            if (j) mpz_mul_ui(acc[i], acc[i], qq);
            else mpz_set_ui(acc[i], 0);
            for (int h=0; h<=k; ++h)
                if (mpz_sgn(c[j][h])) mpz_addmul(acc[i], c[j][h], g[h]);
            if (j==J) {
                mpz_tdiv_qr(out, rem, acc[i], den);
                if (mpz_sgn(rem) || mpz_sgn(out)<=0) {
                    fprintf(stderr,"nonintegral or nonpositive k=%d s=%d\n",k,s);
                    return 4;
                }
                if (!mpz_out_raw(stdout, out)) return 5;
                mpz_mul_ui(den, den, (unsigned long)(q+1)*(q+1));
                mpz_divexact_ui(den, den, (unsigned long)(s+1)*(s+1));
            }
        }
    }
    return fflush(stdout) == EOF;
}
"""
(w/"mom.c").write_text(src)
if cc:
    build = subprocess.run([cc,"-O3",str(w/"mom.c"),"-lgmp","-o",str(w/"mom")],
                           capture_output=True,text=True)
    print("compile status:",build.returncode, build.stderr[:500], flush=True)

module = r'''
from pathlib import Path
import pickle,subprocess
w = Path(__file__).parent
coeff = pickle.loads((w/"coeff.pkl").read_bytes())

def make(k,N,path):
    data = " ".join(str(c) for row in coeff[k] for c in row).encode()
    with Path(path).open("wb") as f:
        subprocess.run([str(w/"mom"),str(k),str(N)],input=data,stdout=f,check=True)

def read(path):
    v = []
    with Path(path).open("rb") as f:
        while tag := f.read(4):
            assert len(tag)==4
            size = int.from_bytes(tag,"big",signed=True)
            assert size>0
            raw=f.read(size)
            assert len(raw)==size
            v.append(int.from_bytes(raw,"big"))
    return v
'''
(w/"moments.py").write_text(module)
if cc and build.returncode == 0:
    sys.path.insert(0,str(w))
    from moments import make,read
    U = [[1]+[0]*80]
    start=time.monotonic()
    for k in range(1,25):
        make(k,80,w/"small.raw")
        col=read(w/"small.raw")
        assert len(col)==81 and col[:k+1]==[factorial(s) for s in range(k+1)]
        assert all(a>=b for a,b in zip(col,U[-1]))
        U.append(col)
    assert U[2]==[comb(2*s,s)//(s+1) for s in range(81)]
    assert [U[k][10]-U[k-1][10] for k in range(1,11)]==[
        1,16795,569794,1604098,1100902,296326,38281,2521,81,1]
    print("small moment columns verified in",round(time.monotonic()-start,2),"s",flush=True)
    start=time.monotonic()
    make(24,1000,w/"bench.raw")
    b=read(w/"bench.raw")
    assert b[:81]==U[24]
    print("k=24 through 1000:",round(time.monotonic()-start,2),"s;",
          "M[1000] bits",b[-1].bit_length(),
          "floor(last ratio)", b[-1]//b[-2])
```
