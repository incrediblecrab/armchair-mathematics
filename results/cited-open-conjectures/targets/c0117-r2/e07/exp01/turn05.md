```python
from math import comb, factorial
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess

K, LIMIT = 24, 4096
start = monotonic()

def det_samples(x, y):
    z = x*x
    S = [1, y]
    for j in range(2, K):
        S.append(z*S[-2] - (j-1)*S[-1])
    prev = [s*x**(K-1-j) for j, s in enumerate(S)]
    old = [1]*K
    ans = [1, 1]
    for k in range(2, K+1):
        curr = []
        for j in range(K-k+1):
            if not old[j]:
                return None
            curr.append((prev[j]**2-prev[abs(j-1)]*prev[j+1])//old[j])
        old, prev = prev, curr
        ans.append(curr[0]//x**((K-1)*k-2*(k*k//4)))
    return ans

def interp(xs, vals):
    a = list(vals)
    for i in range(1, len(a)):
        for j in range(len(a)-1, i-1, -1):
            a[j], rem = divmod(a[j]-a[j-1], xs[j]-xs[j-i])
            assert rem == 0
    p = [a[-1]]
    for j in range(len(a)-2, -1, -1):
        p = [a[j]-xs[j]*p[0]] + [
            p[i-1]-xs[j]*p[i] for i in range(1, len(p))
        ] + [p[-1]]
    return p

def determinant_coefficients():
    samples = [[] for _ in range(K+1)]
    zs = []
    for x in range(1, K*K//4+2):
        zs.append(x*x)
        ys, rows = [], []
        y = 1001
        while len(ys) <= K:
            r = det_samples(x, y)
            if r is not None:
                rows.append(r)
                ys.append(y)
            y += 1
        for k in range(1, K+1):
            if len(samples[k]) <= k*k//4:
                samples[k].append(interp(ys[:k+1], [r[k] for r in rows[:k+1]]))
    coeff = [None]
    for k in range(1, K+1):
        by_h = [interp(zs[:len(samples[k])], col)[::-1] for col in zip(*samples[k])]
        coeff.append(list(zip(*by_h)))
    for x,y in [(147,-13),(151,719)]:
        vv = det_samples(x,y)
        assert all(vv[k] == sum((x*x)**(k*k//4-j)*sum(c*y**h for h,c in enumerate(row))
                                for j,row in enumerate(coeff[k])) for k in range(1,K+1))
    return coeff

src = r"""
#include <stdio.h>
#include <stdlib.h>
#include <gmp.h>

int main(int argc, char **argv) {
    if (argc != 3) return 1;
    int k=atoi(argv[1]), N=atoi(argv[2]), J=k*k/4;
    if (k<1 || k>24 || N<0 || N>30000) return 2;
    mpz_t c[145][25], g[25], acc[145], tmp, den, out, rem;
    int hs[145][25], nh[145]={0};
    mpz_inits(tmp,den,out,rem,NULL);
    for (int j=0;j<=J;++j) {
        mpz_init(acc[j]);
        for (int h=0;h<=k;++h) {
            mpz_init(c[j][h]);
            if (gmp_scanf("%Zd",c[j][h])!=1) return 3;
            if (mpz_sgn(c[j][h])) hs[j][nh[j]++]=h;
        }
    }
    for (int h=0;h<=k;++h) mpz_init_set_ui(g[h], h==0);
    mpz_fac_ui(den,J);
    mpz_mul(den,den,den);
    for (int q=0;q<=N+J;++q) {
        unsigned long qq=(unsigned long)q*q;
        if (q) for (int h=k;h>=0;--h) {
            if (h<k) {
                mpz_mul_ui(tmp,g[h+1],k-h);
                mpz_divexact_ui(tmp,tmp,q);
            } else mpz_set_ui(tmp,0);
            if (h) mpz_addmul_ui(tmp,g[h-1],(unsigned long)h*q);
            mpz_set(g[h],tmp);
        }
        for (int j=(q>N ? q-N : 0); j<=J && j<=q; ++j) {
            int s=q-j, i=s%(J+1);
            if (j) mpz_mul_ui(acc[i],acc[i],qq);
            else mpz_set_ui(acc[i],0);
            for (int l=0;l<nh[j];++l) {
                int h=hs[j][l];
                mpz_addmul(acc[i],c[j][h],g[h]);
            }
            if (j==J) {
                mpz_tdiv_qr(out,rem,acc[i],den);
                if (mpz_sgn(rem) || mpz_sgn(out)<=0) {
                    fprintf(stderr,"bad exact moment at k=%d s=%d\n",k,s);
                    return 4;
                }
                if (!mpz_out_raw(stdout,out)) return 5;
                mpz_mul_ui(den,den,(unsigned long)(q+1)*(q+1));
                mpz_divexact_ui(den,den,(unsigned long)(s+1)*(s+1));
            }
        }
    }
    return fflush(stdout)==EOF;
}
"""

f = {(): 1}
short = [[1]]
for s in range(1,28):
    fn = {}
    for mu, v in f.items():
        for i in range(len(mu)+1):
            if i and i < len(mu) and mu[i-1] == mu[i]:
                continue
            lam = mu+(1,) if i == len(mu) else mu[:i]+(mu[i]+1,)+mu[i+1:]
            fn[lam] = fn.get(lam, 0)+v
    f = fn
    row = [0]*(s+1)
    for lam, v in f.items():
        row[lam[0]] += v*v
    assert sum(row) == factorial(s)
    short.append(row)

U = [[1]+[0]*(LIMIT+1)]
cutoffs = {m:[] for m in range(6,11)}
total_pos = total_zero = 0
least = None
missing = []
with TemporaryDirectory(prefix="lis-cert-") as tmpdir:
    w = Path(tmpdir)
    (w/"mom.c").write_text(src)
    subprocess.run(["cc","-O3",str(w/"mom.c"),"-lgmp","-o",str(w/"mom")],check=True)
    coeff = determinant_coefficients()
    print("Gessel determinant interpolation complete",round(monotonic()-start,1),flush=True)
    for k in range(1,K+1):
        inp = " ".join(str(c) for row in coeff[k] for c in row).encode()
        with (w/"col").open("wb") as file:
            subprocess.run([str(w/"mom"),str(k),str(LIMIT+1)],input=inp,stdout=file,check=True)
        col = []
        with (w/"col").open("rb") as file:
            while tag := file.read(4):
                size = int.from_bytes(tag,"big",signed=True)
                assert len(tag) == 4 and size > 0
                raw = file.read(size)
                assert len(raw) == size
                col.append(int.from_bytes(raw,"big"))
        assert len(col) == LIMIT+2
        assert all(col[s] == sum(short[s][:k+1]) for s in range(len(short)))
        assert all(a >= b for a,b in zip(col,U[-1]))
        if k == 2:
            assert all(col[s] == comb(2*s,s)//(s+1) for s in (80,800,LIMIT))
        U.append(col)
        if k < 12:
            continue
        d, c = k+1, (k-1)**2
        def p(s,j):
            return U[j][s]-U[j-1][s] if 1 <= j <= k else 0
        results = []
        for m in range(6,11):
            if d >= 3*m-4:
                continue
            W = c+sum(short[m][2:])
            N = next((s for s in range(m,LIMIT+1)
                      if col[s+1] > c*col[s] and
                         col[s+1]-col[s] >= W*U[k-1][s]), None)
            if N is None:
                missing.append((m,d))
            cutoffs[m].append(N)
            pos = zero = 0
            for n in range(m,N if N is not None else LIMIT+1):
                A = sum(short[m-1][i]*p(n+1,d-i) for i in range(1,m))
                B = sum(short[m][i]*p(n,d-i) for i in range(1,m+1))
                if A < B:
                    print("COUNTEREXAMPLE (m,n,d,A,B):",(m,n,d,A,B),flush=True)
                    raise SystemExit
                if A == B:
                    zero += 1
                    assert d >= m+n
                else:
                    pos += 1
                    if least is None or A-B < least[0]:
                        least = (A-B,m,n,d,A,B)
            results.append((m,N,pos,zero))
            total_pos += pos
            total_zero += zero
        print("d",d,"(m,cutoff,positives,zeros)",results,
              "elapsed",round(monotonic()-start,1),flush=True)
print("cutoffs by m in ascending d:",cutoffs)
print("finite positives, zeros, least (D,m,n,d,A,B), missing:",
      total_pos,total_zero,least,missing)
```
