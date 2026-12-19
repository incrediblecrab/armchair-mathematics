```python
from pathlib import Path
from tempfile import mkdtemp
import sys

work = Path(mkdtemp(prefix="wilson4-", dir=".")).resolve()
print("Workspace:", work, flush=True)
src = r'''
from collections import Counter, defaultdict
from functools import cache
from itertools import accumulate, groupby
from math import comb, factorial
from time import monotonic

try:
    from gmpy2 import mpz as Z, divexact
    GMP = True
except ImportError:
    Z = int
    GMP = False

# J has q-degree <= sum binom(mu_i,2) <= 31. Its Schur numerator
# has coefficient l1-norm <= 2^n n!: in (2.4) split each Schur
# function on X-tX into skew Schur functions, discard signs, and
# take the squarefree coefficient at q=t=1.
H, M = 96, 32
ONE = Z(1)
assert (1 << (H-1)) > (1 << 22)*factorial(22)

@cache
def parts(n, w=4):
    if n == 0:
        return ((),)
    return tuple((a,)+v for a in range(1,min(n,w)+1)
                 for v in parts(n-a,a))

@cache
def strips(v,r):
    groups = [(a,len(tuple(g))) for a,g in groupby(v)]
    out = []
    def rec(j,left,p):
        if j == len(groups):
            out.append(p+(1,)*left)
            return
        a,m = groups[j]
        for h in range(min(left,m)+1):
            rec(j+1,left-h,p+(a+1,)*h+(a,)*(m-h))
    rec(0,r,())
    return tuple(out)

@cache
def cells(v):
    return {(i,j):(v[i]-j-1,sum(x>j for x in v[i+1:]))
            for i in range(len(v)) for j in range(v[i])}

@cache
def cfac(v):
    return Counter((a,l+1) for a,l in cells(v).values())

def powers(v,w,mu):
    # Coefficient in the solved vertical Pieri equation.  For w=None
    # this multiplies e_r J_v. Otherwise it multiplies -J_w.
    ans = cfac(mu).copy()
    if w is None:
        ans.subtract(cfac(v))
    else:
        ans.subtract(cfac(w))
        rows = {i for i,x in enumerate(w) if i>=len(v) or x!=v[i]}
        cols = {w[i]-1 for i in rows}
        for (i,j),(a,l) in cells(v).items():
            if i not in rows and j in cols:
                A,L = cells(w)[i,j]
                ans[A,L+1] += 1
                ans[a+1,l] += 1
                ans[a,l+1] -= 1
                ans[A+1,L] -= 1
    return {f:h for f,h in ans.items() if h}

def times(x,ks):
    for k in ks:
        x -= x << k
    return x

def divide(x,k):
    # Exact division by 1-2^k. With Python integers, use its
    # geometric inverse modulo a power of two bounding the quotient.
    if not x:
        return x
    if GMP:
        d = 1-(ONE<<k)
        y = divexact(x,d)
    else:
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

def shifts(p):
    return sorted(H*(a+M*b) for (a,b),m in p.items() for _ in range(m))

def degree(n,past):
    table = {}
    for mu in sorted(parts(n)):
        r = mu.count(mu[0])
        v = tuple(x for x in (min(a,mu[0]-1) for a in mu) if x)
        lhs = defaultdict(int)
        for la,val in past[v].items():
            for out in strips(la,r):
                lhs[out] += val
        terms = [(powers(v,None,mu),lhs,1)]
        for w in strips(v,r):
            if w!=mu:
                assert w in table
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
                sums[la] += sign*times(val,ks)
        ds = shifts(den)
        row = {}
        for la,x in sums.items():
            if x:
                for k in reversed(ds):
                    x = divide(x,k)
                row[la] = x
        assert row[mu]==times(ONE,shifts(cfac(mu)))
        table[mu] = row
    return table

def split(x,bits):
    mask = (ONE<<bits)-1
    half = ONE<<(bits-1)
    while x:
        v = x&mask
        if v>=half:
            v -= mask+1
        yield v
        x = (x-v)>>bits

def repack(x,W):
    out = []
    for z in split(x,H*M):
        a = list(split(z,H))
        assert len(a)<=M
        v = Z(0)
        for c in reversed(a):
            v = (v<<W)+c
        out.append(v)
    return out

@cache
def repunit(W,L):
    return ((ONE<<(W*L))-1)//((ONE<<W)-1)

def scan(n,table):
    totals = Counter()
    # If N(q) is the specialized, shifted numerator, each coefficient
    # of N/(q-1)^n is bounded by ||N||_1 * binom(deg(N)+n,n).
    maxdeg = 31+2*n*(n+n*(n-1)//2)
    W = 8*((((1<<n)*factorial(n)*comb(maxdeg+n,n)).bit_length()+2+7)//8)
    base = ONE<<W
    denominator = (base-1)**n
    for mu in sorted((m for m in table if m[0]==4 and len(m)>=4),
                     key=lambda m:(len(set(m))!=4,m)):
        totals['shapes'] += 1
        rich = len(set(mu))==4
        totals['all_four_shapes'] += rich
        pre = list(accumulate(mu)) + [n]*n
        for la in parts(n):
            if n-len(la)<5 or any(x>y for x,y in zip(accumulate(la),pre)):
                continue
            z = repack(table[mu].get(la,0),W)
            for d in range(1,2*n+1):
                if any(a>d*(len(la)-i) for i,a in enumerate(mu)):
                    continue
                totals['triples'] += 1
                totals['all_four_triples'] += rich
                v = Z(0)
                for c in z:
                    v = (v<<(W*d))+c
                if not v:
                    totals['zeros'] += 1
                    continue
                if GMP:
                    y = divexact(v,denominator)
                    assert y*denominator==v
                else:
                    y,rem = divmod(v,denominator)
                    assert not rem
                # Balanced radix digits are the exact coefficients. Adding
                # B/2 in each lane makes its high bit 0 iff it was negative.
                L = (abs(y).bit_length()+W-1)//W+1
                flags = repunit(W,L)<<(W-1)
                bad = flags & ~(y+flags)
                if bad:
                    i = ((bad&-bad).bit_length()-1)//W
                    c = int(((y+flags)>>(W*i))&(base-1))-int(base>>1)
                    print("NEGATIVE",mu,la,-d,i-d*(len(z)-1),c,flush=True)
                    raise ArithmeticError("candidate needs orthogonality verification")
                totals['nonzeros'] += 1
                if (mu,la,d)==((4,3,2,2,1),(3,3,2,2,1,1),1):
                    a = list(map(int,split(y,W)))
                    i = next(i for i,c in enumerate(a) if c)
                    print("benchmark",mu,la,-d,"lowest exponent",i-d*(len(z)-1),
                          "coefficients",a[i:],flush=True)
    assert totals['triples']==totals['zeros']+totals['nonzeros']
    return dict(totals)
'''
(work/"search4.py").write_text(src)
sys.path.insert(0,str(work))
import search4 as s
start = s.monotonic()
past = {():{():s.ONE}}
for n in range(1,13):
    table = s.degree(n,past)
    past.update((m,row) for m,row in table.items() if m[0]<=3)
print("GMP:",s.GMP,"generic Pieri through n=12, seconds:",round(s.monotonic()-start,2),flush=True)
print("n=12",s.scan(12,table),"total seconds:",round(s.monotonic()-start,2),flush=True)
```
