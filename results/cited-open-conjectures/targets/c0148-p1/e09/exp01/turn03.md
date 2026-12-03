```python
from collections import Counter, defaultdict
from functools import cache
from itertools import accumulate, groupby
from math import comb, factorial, prod
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes as ct
import subprocess

# Self-contained: no files from a previous run are needed.
start = monotonic()
H, M = 96, 32
assert 2**(H-1) > 2**22 * factorial(22)

@cache
def parts(n,w):
    if not n:
        return ((),)
    return tuple((a,)+p for a in range(1,min(n,w)+1) for p in parts(n-a,a))

@cache
def strips(v,r):
    groups = [(a,len(tuple(g))) for a,g in groupby(v)]
    def rec(i,left):
        if i==len(groups):
            yield (1,)*left
        else:
            a,m = groups[i]
            for k in range(min(m,left)+1):
                for tail in rec(i+1,left-k):
                    yield (a+1,)*k+(a,)*(m-k)+tail
    return tuple(rec(0,r))

@cache
def cells(v):
    return {(i,j):(a-j-1,sum(x>j for x in v[i+1:]))
            for i,a in enumerate(v) for j in range(a)}

@cache
def cf(v):
    return Counter((a,l+1) for a,l in cells(v).values())

def powers(v,w,mu):
    p = cf(mu).copy()
    p.subtract(cf(v if w is None else w))
    if w is not None:
        rows = {i for i,x in enumerate(w) if i>=len(v) or x!=v[i]}
        cols = {w[i]-1 for i in rows}
        for (i,j),(a,l) in cells(v).items():
            if i not in rows and j in cols:
                A,L = cells(w)[i,j]
                p[A,L+1] += 1
                p[a+1,l] += 1
                p[a,l+1] -= 1
                p[A+1,L] -= 1
    return {f:m for f,m in p.items() if m}

def shifts(p):
    return sorted(H*(a+M*b) for (a,b),m in p.items() for _ in range(m))

def mul(x,ks):
    for k in ks:
        x -= x<<k
    return x

def divide(x,k):
    a = abs(x)
    s = max(1,a.bit_length()-k+2)
    mask = (1<<s)-1
    z = (-a)&mask
    h = k
    while h<s:
        z = (z+(z<<h))&mask
        h *= 2
    y = -z if x>0 else z
    assert y-(y<<k)==x
    return y

def degree(n,past,wmax):
    table = {}
    for mu in sorted(parts(n,wmax)):
        r = mu.count(mu[0])
        v = tuple(min(a,mu[0]-1) for a in mu if mu[0]>1)
        lhs = defaultdict(int)
        for la,val in past[v].items():
            for out in strips(la,r):
                lhs[out] += val
        terms = [(powers(v,None,mu),lhs,1)]
        for w in strips(v,r):
            if w!=mu:
                terms.append((powers(v,w,mu),table[w],-1))
        den = Counter()
        for p,_,_ in terms:
            for f,m in p.items():
                den[f] = max(den[f],-m)
        sums = defaultdict(int)
        for p,vec,sign in terms:
            factors = den.copy()
            factors.update(p)
            assert all(x>=0 for x in factors.values())
            ks = shifts(factors)
            for la,val in vec.items():
                sums[la] += sign*mul(val,ks)
        ds = shifts(den)[::-1]
        row = {}
        for la,x in sums.items():
            if x:
                for k in ds:
                    x = divide(x,k)
                row[la] = x
        assert row[mu]==mul(1,shifts(cf(mu)))
        table[mu] = row
    return table

def split(x,b):
    half = 1<<(b-1)
    mask = 2*half-1
    while x:
        a = ((x+half)&mask)-half
        yield a
        x = (x-a)>>b

def eligible(n):
    for mu in sorted((p for p in parts(n,4) if p[0]==4 and len(p)>=4),
                     key=lambda p:(len(set(p))!=4,p)):
        pre = tuple(accumulate(mu))+(n,)*n
        for la in parts(n,4):
            if n-len(la)<5 or any(a>b for a,b in zip(accumulate(la),pre)):
                continue
            d0 = max((a+len(la)-i-1)//(len(la)-i) for i,a in enumerate(mu))
            yield mu,la,d0

def census(n):
    shapes = {p for p in parts(n,4) if p[0]==4 and len(p)>=4}
    pairs = list(eligible(n))
    return (len(shapes), sum(len(set(p))==4 for p in shapes), len(pairs),
            sum(2*n-d+1 for _,_,d in pairs))

print("Scope: n -> (shapes, all-four shapes, eligible pairs, eligible triples)",
      {n:census(n) for n in range(12,23)},flush=True)

# The C kernel only performs integer arithmetic. Each (q,t) coefficient
# of the generic numerator occupies one balanced 96-bit digit. Repack at
# B=2^W, form B^(d*T) N(B,B^-d), divide exactly by (B-1)^n, and check
# every base-B lane. The first negative lane has its high bit set, since
# all preceding balanced digits were nonnegative.
C = r'''
#include <gmp.h>
#include <limits.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

int scan(const unsigned char *buf, size_t nb, int sign, int W,
         int n, int lo, int hi) {
    if (GMP_NUMB_BITS!=64 || W%64) return INT_MIN;
    if (!nb) return 0;
    int N=(int)(nb/(12*32))+2, stride=W/64, carry=0, count=0;
    mpz_t *z=calloc((size_t)N,sizeof(mpz_t));
    if (!z) return INT_MIN;
    for (int j=0;j<N;j++) mpz_init(z[j]);
    mpz_t v,h,unit,pos,neg,y,den,check;
    mpz_inits(v,h,unit,pos,neg,y,den,check,NULL);
    mpz_setbit(h,95); mpz_setbit(unit,96);
    for (size_t i=0;i<=(nb+11)/12;i++) {
        size_t off=i*12, k=off<nb ? nb-off:0;
        if(k>12) k=12;
        if(k) mpz_import(v,k,-1,1,0,0,buf+off); else mpz_set_ui(v,0);
        if(carry) mpz_add_ui(v,v,1);
        carry=mpz_cmp(v,h)>=0;
        if(carry) mpz_sub(v,v,unit);
        if(mpz_sgn(v)) {
            mpz_mul_2exp(v,v,(i%32)*W);
            if(sign<0) mpz_sub(z[i/32],z[i/32],v);
            else mpz_add(z[i/32],z[i/32],v);
        }
    }
    int nz=N;
    while(nz && !mpz_sgn(z[nz-1])) --nz;
    mpz_set_ui(den,0); mpz_setbit(den,W);
    mpz_sub_ui(den,den,1); mpz_pow_ui(den,den,n);
    for(int d=lo;d<=hi && nz;d++) {
        size_t L=(size_t)((nz-1)*d+35)*stride+1;
        mp_limb_t *p=mpz_limbs_write(pos,L), *m=mpz_limbs_write(neg,L);
        memset(p,0,L*sizeof(*p)); memset(m,0,L*sizeof(*m));
        for(int j=0;j<nz;j++) {
            size_t k=mpz_size(z[j]);
            if(!k) continue;
            size_t off=(size_t)(nz-1-j)*d*stride;
            mp_limb_t *a=(mpz_sgn(z[j])>0?p:m)+off;
            mp_limb_t c=mpn_add_n(a,a,mpz_limbs_read(z[j]),k);
            while(c) { ++a[k]; c=(a[k]==0); ++k; }
        }
        mpz_limbs_finish(pos,L); mpz_limbs_finish(neg,L);
        mpz_sub(v,pos,neg);
        if(!mpz_sgn(v)) continue;
        mpz_divexact(y,v,den);
        mpz_mul(check,y,den);
        if(mpz_cmp(check,v)) {count=INT_MIN;break;}
        size_t k=mpz_size(y);
        const mp_limb_t *a=mpz_limbs_read(y);
        if(mpz_sgn(y)<0) {
            for(size_t j=0;j<=k/stride+1;j++)
                if(mpz_tstbit(y,(j+1)*W-1)) {
                    count=-(1+20000*d+(int)j); break;
                }
        } else {
            for(size_t i=stride-1;i<k;i+=stride)
                if(a[i]>>63) {count=-(1+20000*d+(int)(i/stride));break;}
        }
        if(count<0) break;
        ++count;
    }
    for(int j=0;j<N;j++) mpz_clear(z[j]);
    free(z); mpz_clears(v,h,unit,pos,neg,y,den,check,NULL);
    return count;
}
'''
tmp = TemporaryDirectory(prefix="w4arith-")
root = Path(tmp.name)
lib = None
try:
    (root/"arith.c").write_text(C)
    build = subprocess.run(["cc","-O3","-shared","-fPIC",str(root/"arith.c"),
                            "-lgmp","-o",str(root/"arith.so")],capture_output=True)
    if build.returncode:
        print("Native kernel unavailable:",build.stderr.decode()[:500],flush=True)
    else:
        lib = ct.CDLL(str(root/"arith.so")).scan
        lib.argtypes = [ct.c_char_p,ct.c_size_t]+[ct.c_int]*5
        lib.restype = ct.c_int
except OSError as err:
    print("Native kernel unavailable:",err,flush=True)
print("GMP scan:",bool(lib),flush=True)

def planes(x):
    return [list(split(v,H)) for v in split(x,H*M)]

def polynomial(x,n,d,W):
    z = planes(x)
    B = 1<<W
    v = 0
    for a in z:
        v = (v<<(W*d))+sum(c<<(i*W) for i,c in enumerate(a))
    y,rem = divmod(v,(B-1)**n)
    assert rem==0
    return -d*(len(z)-1),list(split(y,W))

def scan_table(n,table):
    totals = Counter()
    seen = set()
    for mu,la,d0 in eligible(n):
        seen.add(mu)
        rich = len(set(mu))==4
        triples = 2*n-d0+1
        totals["triples"] += triples
        totals["all_four_triples"] += rich*triples
        x = table[mu].get(la,0)
        nonzeros = 0
        if x:
            # From the second paper (31), at most n!/prod(la_i!) tableaux.
            # After normalization, each bottom cell contributes [d]; each
            # other factor has l1 norm <= 2n*(leg_mu(c)+1) for d<=2n.
            bound = (factorial(n)//prod(factorial(b) for b in la)
                     *(2*n)**n*prod(l+1 for (i,j),(a,l) in cells(mu).items() if j))
            W = 64*((bound.bit_length()+1+63)//64)
            if lib:
                raw = abs(x).to_bytes((abs(x).bit_length()+7)//8,"little")
                nonzeros = lib(raw,len(raw),1 if x>0 else -1,W,n,d0,2*n)
                assert nonzeros!=-(1<<31),"exact division or native arithmetic failed"
                if nonzeros<0:
                    d,j = divmod(-nonzeros-1,20000)
                    e,A = polynomial(x,n,d,W)
                    assert A[j]<0
                    print("CANDIDATE",mu,la,-d,e+j,A[j],flush=True)
                    raise ArithmeticError("recompute with (2.1) before reporting")
            else:
                for d in range(d0,2*n+1):
                    e,A = polynomial(x,n,d,W)
                    for j,c in enumerate(A):
                        if c<0:
                            print("CANDIDATE",mu,la,-d,e+j,c,flush=True)
                            raise ArithmeticError("verify with (2.1)")
                    nonzeros += bool(A)
            if (mu,la)==((4,3,3,2,1),(3,3,2,2,2,1)):
                e,A = polynomial(x,n,1,W)
                j = next((j for j,c in enumerate(A) if c),len(A))
                print("benchmark",mu,la,-1,"min exponent",e+j,"coefficients",A[j:],flush=True)
        totals["nonzeros"] += nonzeros
        totals["zeros"] += triples-nonzeros
    shapes,rich,_,triples = census(n)
    assert totals["triples"]==triples
    totals.update(shapes=shapes,all_four_shapes=rich)
    return dict(totals)

@cache
def chi(la,rho):
    if not rho:
        return int(not la)
    h,r = len(la),rho[0]
    beads = {x+h-1-i for i,x in enumerate(la)}
    ans = 0
    for b in beads:
        a = b-r
        if a<0 or a in beads:
            continue
        moved = sorted((beads-{b})|{a},reverse=True)
        nu = tuple(v for i,y in enumerate(moved) if (v:=y-h+1+i))
        ans += (-1)**sum(a<c<b for c in beads)*chi(nu,rho[1:])
    return ans

def orth(table):
    from fractions import Fraction
    from math import lcm
    rs = parts(12,12)
    weights = [prod(Fraction(2**a-1,3**a-1) for a in r)/
               prod(a**k*factorial(k) for a,k in Counter(r).items()) for r in rs]
    D = lcm(*(w.denominator for w in weights))
    ws = [int(D*w) for w in weights]
    previous = []
    for mu,row in table.items():
        co = {la:sum(3**b*sum(c*2**a for a,c in enumerate(p))
                     for b,p in enumerate(planes(x))) for la,x in row.items()}
        assert co[mu]==prod(1-2**a*3**b for (a,b),m in cf(mu).items() for _ in range(m))
        ch = [sum(x*chi(la,r) for la,x in co.items()) for r in rs]
        assert all(sum(a*b for a,b in zip(ch,other))==0 for other in previous)
        previous.append([a*w for a,w in zip(ch,ws)])
    print("n=12 off-diagonal (2.1) checks at (q,t)=(2,3):",
          comb(len(previous),2),flush=True)

past = {():{():1}}
for n in range(1,23):
    tic = monotonic()
    table = degree(n,past,3 if n<12 else 4)
    if n==12:
        orth(table)
    built = monotonic()-tic
    if n>=12:
        result = scan_table(n,table)
        if n==12:
            assert (result["nonzeros"],result["zeros"])==(3804,25)
        print("n",n,result,"build",round(built,2),"scan",round(monotonic()-tic-built,2),
              "elapsed",round(monotonic()-start,1),flush=True)
    past.update((m,row) for m,row in table.items() if m[0]<=3)
    del table
    for m in list(past):
        if m and sum(m)+m.count(m[0])<=n:
            del past[m]
    if n>=12 and monotonic()-start+2.6*(monotonic()-tic)>280:
        break
tmp.cleanup()
```
