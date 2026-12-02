```python
from fractions import Fraction
from itertools import product
from math import comb, prod
from pathlib import Path
from subprocess import run, TimeoutExpired
from tempfile import TemporaryDirectory
from time import monotonic

source = r"""
#include <stdio.h>
#include <stdlib.h>
#include <gmp.h>

typedef struct { mpz_t c[9]; } Jet;
static Jet P[100], A[24][24], q, one;

static void init(Jet *p, int V) {
    for (int h=0; h<=V; ++h) mpz_init(p->c[h]);
}

int main(int argc, char **argv) {
    if (argc != 4) return 1;
    int r=atoi(argv[1]), s=atoi(argv[2]), g=atoi(argv[3]), V=r/2;
    if (r<6 || r>24) return 2;
    if (V>8) V=8;
    int J[24], L[9]={0};
    for (int j=0;j<r;++j) J[j]=s+j+(j>=r/2?g:0);
    int N=J[r-1]+r-1;
    if (N>=100) return 2;
    for (int v=1;v<=V;++v) L[v]=L[v-1]+J[r-v];
    for (int n=0;n<=N;++n) init(&P[n],V);
    for (int i=0;i<r;++i) for (int j=0;j<r;++j) init(&A[i][j],V);
    init(&q,V); init(&one,V);
    mpz_set_ui(one.c[0],1); mpz_set_ui(P[0].c[0],1);
    mpz_t scale,content,vand,B,t,u;
    mpz_inits(scale,content,vand,B,t,u,NULL);
    mpz_set_ui(vand,1);
    for (int j=0;j<r;++j) for (int i=0;i<j;++i) mpz_mul_ui(vand,vand,J[j]-J[i]);

    for (int x=1;x<=L[V]+2;++x) {
        for (int n=1;n<=N;++n) {
            Jet *p=&P[n];
            mpz_set_ui(p->c[0],x);
            for (int k=1;k<=V;++k) mpz_set_ui(p->c[k],0);
            for (int h=1;h<n;++h) {
                for (int k=h<V?h:V;k>0;--k) {
                    mpz_mul_ui(p->c[k],p->c[k],x+h);
                    mpz_addmul_ui(p->c[k],p->c[k-1],n-h);
                }
                mpz_mul_ui(p->c[0],p->c[0],x+h);
            }
        }
        mpz_set_ui(scale,1);
        for (int j=0;j<r;++j) {
            mpz_set_ui(content,0);
            for (int i=0;i<r && mpz_cmp_ui(content,1)!=0;++i)
                for (int k=0;k<=V;++k) mpz_gcd(content,content,P[i+J[j]].c[k]);
            mpz_mul(scale,scale,content);
            for (int i=0;i<r;++i) for (int k=0;k<=V;++k)
                mpz_divexact(A[i][j].c[k],P[i+J[j]].c[k],content);
        }
        for (int k=0;k<r-1;++k) {
            Jet *piv=&A[k][k], *old=k?&A[k-1][k-1]:&one;
            if (mpz_sgn(old->c[0])==0) return 3;
            for (int i=k+1;i<r;++i) for (int j=k+1;j<r;++j) {
                Jet *y=&A[i][j], *a=&A[i][k], *z=&A[k][j];
                for (int h=0;h<=V;++h) {
                    mpz_mul(q.c[h],piv->c[0],y->c[h]);
                    mpz_submul(q.c[h],a->c[0],z->c[h]);
                    for (int l=1;l<=h;++l) {
                        mpz_addmul(q.c[h],piv->c[l],y->c[h-l]);
                        mpz_submul(q.c[h],a->c[l],z->c[h-l]);
                        mpz_submul(q.c[h],old->c[l],q.c[h-l]);
                    }
                    mpz_divexact(q.c[h],q.c[h],old->c[0]);
                }
                for (int h=0;h<=V;++h) mpz_swap(y->c[h],q.c[h]);
            }
        }
        Jet *H=&A[r-1][r-1];
        mpz_set_ui(B,1);
        for (int j=0;j<r;++j) mpz_mul(B,B,P[J[j]].c[0]);
        mpz_mul(t,B,vand); mpz_mul(u,scale,H->c[0]);
        if (mpz_cmp(t,u)) return 4;
        for (int v=1;v<=V;++v) {
            mpz_divexact(B,B,P[J[r-v]].c[0]);
            if (v<3 || x>L[v]+2) continue;
            mpz_mul(t,scale,H->c[v]);
            if (!mpz_divisible_p(t,B)) return 5;
            mpz_divexact(u,t,B);
            mpz_out_str(stdout,16,u); putchar(' ');
        }
        putchar('\n');
    }
    return 0;
}
"""

def reconstruct(values):
    f = values[:-1]
    newton = []
    fac = 1
    for k in range(len(f)):
        c, rem = divmod(f[0], fac)
        assert not rem
        newton.append(c)
        f = [y-x for x,y in zip(f,f[1:])]
        fac *= k+1
    p = [newton[-1]]
    for k in reversed(range(len(newton)-1)):
        a = k+1
        p = [newton[k]-a*p[0]] + [x-a*y for x,y in zip(p,p[1:])] + [p[-1]]
    check = 0
    for c in reversed(p):
        check = check*len(values)+c
    assert check == values[-1]
    return p

def examine(exe, r, s, g, budget):
    J = [s+k+g*(k>=r//2) for k in range(r)]
    S, d = sum(J), comb(r,2)
    D = S+d
    vs = range(3,min(8,r//2)+1)
    L = {v:sum(J[-v:]) for v in vs}
    samples = {v:[] for v in vs}
    lines = run([exe,str(r),str(s),str(g)],capture_output=True,check=True,
                timeout=budget).stdout.splitlines()
    assert len(lines)==L[max(vs)]+2
    for x,line in enumerate(lines,1):
        active = [v for v in vs if x<=L[v]+2]
        for v,c in zip(active,line.split(),strict=True):
            samples[v].append(int(c,16))
    vand = prod(y-x for k,y in enumerate(J) for x in J[:k])
    counts = [0]*7
    for v in vs:
        q = reconstruct(samples[v])
        p = q[:]
        for j in J[:-v]:
            for h in range(j):
                p = [h*p[0]] + [a+h*b for a,b in zip(p,p[1:])] + [p[-1]]
        assert len(p)==S+1
        for t,c in enumerate(p):
            if c<0:
                print("COUNTEREXAMPLE I,J,(t,u,v),coefficient:",
                      list(range(r)),J,(t,D-t-v,v),c,flush=True)
                raise SystemExit
        support = [t for t,c in enumerate(p) if c]
        result = (1,len(support),p.count(0),d-v,sum(c<0 for c in q),
                  int(support!=list(range(r-int(s==0),S+1))),
                  int(p[-1]!=vand*comb(d,v)))
        counts = [a+b for a,b in zip(counts,result)]
        if (r,s,g,v)==(8,0,16,4):
            t=49
            print("Example: I,J,(t,u,v),coefficient:",
                  list(range(r)),J,(t,D-t-v,v),p[t],flush=True)
        if (r,s,g,v)==(24,1,48,8):
            t=S-4
            print("Largest-gap example: I,J,(t,u,v),coefficient/Vandermonde(J):",
                  list(range(r)),J,(t,D-t-v,v),Fraction(p[t],vand),flush=True)
    return counts

start = monotonic()
with TemporaryDirectory() as tmp:
    exe = str(Path(tmp)/"jets")
    run(["cc","-O3","-std=c99","-x","c","-","-o",exe,"-lgmp"],
        input=source,text=True,check=True)
    print("counts = layers, positives, zeros through S, forced zeros above S through D-v,"
          " quotient negatives, support mismatches, leading-coefficient mismatches",flush=True)
    total = [0]*7
    for r in (8,12,16,24):
        subtotal = [0]*7
        for s,g in product((0,1),(0,r,2*r)):
            now = monotonic()
            budget = 283-(now-start)
            if budget<4:
                print("First unfinished case:",(r,s,g),flush=True)
                raise SystemExit
            try:
                counts = examine(exe,r,s,g,budget)
            except TimeoutExpired:
                print("First unfinished case:",(r,s,g),flush=True)
                raise SystemExit
            subtotal = [a+b for a,b in zip(subtotal,counts)]
            print((r,s,g),counts,"sec",round(monotonic()-now,2),flush=True)
        total = [a+b for a,b in zip(total,subtotal)]
        print("rank total",r,subtotal,flush=True)
    print("GRAND TOTAL",total,flush=True)
```
