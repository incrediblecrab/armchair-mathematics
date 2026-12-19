```python
from collections import Counter, defaultdict
from functools import cache
from itertools import accumulate, groupby
from math import factorial, prod
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes as ct
import subprocess

start = monotonic()
nmax, H, M = 22, 96, 32
assert 2**(H-1) > 2**22 * factorial(22)

@cache
def parts(n,w):
    if n == 0:
        return ((),)
    return tuple((a,)+p for a in range(1,min(n,w)+1) for p in parts(n-a,a))

@cache
def strips(v,r):
    groups = [(a,len(tuple(g))) for a,g in groupby(v)]
    def walk(i,left):
        if i == len(groups):
            yield (1,)*left
            return
        a,m = groups[i]
        for k in range(min(m,left)+1):
            for tail in walk(i+1,left-k):
                yield (a+1,)*k+(a,)*(m-k)+tail
    return tuple(walk(0,r))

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
            assert min(factors.values(),default=0)>=0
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

def benchmark(x,n,d,W):
    z = [list(split(v,H)) for v in split(x,H*M)]
    v = 0
    for p in z:
        v = (v<<(W*d))+sum(c<<(i*W) for i,c in enumerate(p))
    y,rem = divmod(v,((1<<W)-1)**n)
    assert rem==0
    a = list(split(y,W))
    j = next((i for i,c in enumerate(a) if c),len(a))
    return j-d*(len(z)-1),a[j:]

C = r'''
#include <gmp.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* Return the first bad d (0 if none), and the bitmask of zero polynomials. */
int scan(const unsigned char *buf, size_t nb, int sign, int W, int n,
         int lo, int hi, uint64_t *zeros) {
    if (GMP_NUMB_BITS!=64 || W%64 || hi>=64) return -1;
    *zeros=0;
    int N=(int)(nb/(12*32))+2, stride=W/64, carry=0, status=0;
    mpz_t *z=calloc((size_t)N,sizeof(mpz_t));
    if (!z) return -1;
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
    for(int d=lo;d<=hi;d++) {
        if(!nz) { *zeros|=UINT64_C(1)<<d; continue; }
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
        if(!mpz_sgn(v)) { *zeros|=UINT64_C(1)<<d; continue; }
        mpz_divexact(y,v,den);
        mpz_mul(check,y,den);
        if(mpz_cmp(check,v)) {status=-2;break;}
        if(mpz_sgn(y)<0) {status=d;break;}
        size_t k=mpz_size(y);
        const mp_limb_t *a=mpz_limbs_read(y);
        for(size_t i=stride-1;i<k;i+=stride)
            if(a[i]>>63) {status=d;break;}
        if(status) break;
    }
    for(int j=0;j<N;j++) mpz_clear(z[j]);
    free(z); mpz_clears(v,h,unit,pos,neg,y,den,check,NULL);
    return status;
}
'''

past = {():{():1}}
for n in range(1,23):
    table = degree(n,past,4 if n==22 else 3)
    if n<22:
        past.update(table)
        for m in list(past):
            if m and sum(m)+m.count(m[0])<=n:
                del past[m]
    if n in (16,20,22):
        print("Generic construction through",n,"elapsed",round(monotonic()-start,1),flush=True)
del past

with TemporaryDirectory(prefix="w4final-") as tmp:
    root = Path(tmp)
    (root/"arith.c").write_text(C)
    subprocess.run(["cc","-O3","-shared","-fPIC",str(root/"arith.c"),
                    "-lgmp","-o",str(root/"arith.so")],check=True)
    lib = ct.CDLL(str(root/"arith.so")).scan
    lib.argtypes = [ct.c_char_p,ct.c_size_t]+[ct.c_int]*5+[ct.POINTER(ct.c_uint64)]
    lib.restype = ct.c_int
    totals, by_d = Counter(), Counter()
    n = 22
    shapes = sorted((m for m in table if m[0]==4 and len(m)>=4),
                    key=lambda m:(len(set(m))!=4,m))
    for mu in shapes:
        rich = len(set(mu))==4
        totals["shapes"] += 1
        totals["rich_shapes"] += rich
        pre = list(accumulate(mu))+[n]*n
        for la in parts(n,4):
            if n-len(la)<5 or any(a>b for a,b in zip(accumulate(la),pre)):
                continue
            d0 = max((a+len(la)-i-1)//(len(la)-i) for i,a in enumerate(mu))
            assert 1<=d0<=2*n
            T = 2*n-d0+1
            totals["pairs"] += 1
            totals["triples"] += T
            totals["rich_triples"] += rich*T
            x = table[mu].get(la,0)
            bound = (factorial(n)//prod(factorial(b) for b in la)
                     *(2*n)**n*prod(l+1 for (i,j),(a,l) in cells(mu).items() if j))
            W = 64*((bound.bit_length()+64)//64)
            assert (1<<(W-1))>bound
            raw = abs(x).to_bytes((abs(x).bit_length()+7)//8,"little")
            zeros = ct.c_uint64()
            status = lib(raw,len(raw),1 if x>=0 else -1,W,n,d0,2*n,ct.byref(zeros))
            assert status>=0, ("arithmetic failure",mu,la,status)
            if status:
                e,A = benchmark(x,n,status,W)
                j = next(i for i,c in enumerate(A) if c<0)
                print("CANDIDATE",mu,la,-status,e+j,A[j],flush=True)
                raise ArithmeticError("independently recompute from (2.1)")
            mask = zeros.value
            nz = mask.bit_count()
            totals["zeros"] += nz
            totals["nonzeros"] += T-nz
            totals["rich_zeros"] += rich*nz
            while mask:
                bit = mask&-mask
                by_d[bit.bit_length()-1] += 1
                mask ^= bit
            if (mu,la)==((4,4,4,3,3,2,1,1),(4,4,3,3,3,3,1,1)):
                from sympy import Poly, symbols, factor_list
                q = symbols("q")
                e,A = benchmark(x,n,1,W)
                if A:
                    f = Poly.from_list(A[::-1],q)
                    print("n=22 benchmark",mu,la,"k=-1, shift",e,
                          "factorization",factor_list(f.as_expr()),flush=True)
                else:
                    print("n=22 benchmark",mu,la,"k=-1, identically zero",flush=True)
        if totals["shapes"]==34:
            print("All 34 four-length inputs complete:",dict(totals),flush=True)
    assert (totals["shapes"],totals["rich_shapes"],totals["pairs"],totals["triples"])==(84,34,5230,230061)
    assert totals["triples"]==totals["zeros"]+totals["nonzeros"]
    print("n=22",dict(totals),"zeros by d",dict(sorted(by_d.items())),
          "elapsed",round(monotonic()-start,1),flush=True)
    earlier = {
        "shapes":[14,18,23,27,34,39,47,54,64,72],
        "rich_shapes":[2,3,5,6,9,11,15,18,23,27],
        "pairs":[160,268,441,611,947,1241,1768,2294,3156,3942],
        "triples":[3829,6949,12317,18307,30267,42165,63604,87138,126189,165523],
        "rich_triples":[624,1248,2968,4200,8224,12138,20952,29260,45520,61992],
        "zeros":[25,35,45,54,73,74,93,103,129,133],
        "nonzeros":[3804,6914,12272,18253,30194,42091,63511,87035,126060,165390],
    }
    summary = {k:sum(v)+totals[k] for k,v in earlier.items()}
    assert summary["zeros"]+summary["nonzeros"]==summary["triples"]
    print("12<=n<=22 combined:",summary,flush=True)
```
