```python
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import accumulate, permutations
from math import factorial, prod
from time import monotonic

@cache
def parts(n, cap=None):
    if n == 0:
        return ((),)
    cap = min(n, n if cap is None else cap)
    return tuple((a,) + p for a in range(cap, 0, -1) for p in parts(n-a, a))

@cache
def cells(p):
    return {(i,j): (v-j-1, sum(u > j for u in p[i+1:]))
            for i,v in enumerate(p) for j in range(v)}

@cache
def strips(p, r):
    # Interlacing is equivalent to removing a horizontal strip.
    if r == 0:
        return (p,)
    out = []
    def visit(i, left, prefix):
        if not left:
            out.append(tuple(x for x in prefix + p[i:] if x))
        elif i < len(p):
            gap = p[i] - (p[i+1] if i+1 < len(p) else 0)
            for k in range(min(gap,left)+1):
                visit(i+1, left-k, prefix+(p[i]-k,))
    visit(0,r,())
    return tuple(out)

@cache
def transitions(p, r):
    # (c_p/c_v) psi_{p/v}, as signed multiplicities of (1-q^a t^b).
    out = []
    for v in strips(p,r):
        cp, cv = cells(p), cells(v)
        new = cp.keys() - cv.keys()
        rows = {i for i,j in new}
        cols = {j for i,j in new}
        factors = Counter()
        for (i,j),(a,l) in cp.items():
            prime = i in rows and j not in cols
            factors[a+int(prime), l+int(not prime)] += 1
            if (i,j) in cv:
                h,k = cv[i,j]
                factors[h+int(prime), k+int(not prime)] -= 1
        out.append((v, tuple((a,b,e) for (a,b),e in factors.items() if e)))
    return tuple(out)

@cache
def jt(p):
    # s_p in the h basis.
    terms = Counter()
    for perm in permutations(range(len(p))):
        hs = [a-i+perm[i] for i,a in enumerate(p)]
        if min(hs,default=0) >= 0:
            inv = sum(u>v for i,u in enumerate(perm) for v in perm[i+1:])
            terms[tuple(sorted(filter(None,hs),reverse=True))] += (-1)**inv
    return terms

@cache
def extraction(lam):
    eta = tuple(a-1 for a in lam if a>1)
    terms = Counter()
    for i in range(sum(eta)+1):
        for tau in strips(eta,i):
            for rho,c in jt(tau).items():
                terms[rho] += (-1)**i*c
    return tuple((rho,c) for rho,c in terms.items() if c)

def numerators(mu, targets):
    n = sum(mu)
    A = sum(x*(x-1)//2 for x in mu)
    R = n + sum(i*x for i,x in enumerate(mu))
    K = A+1
    # (2.5) bounds both degrees; (31) of the second paper bounds the
    # coefficient l1 norm by n! 2^n (at most n! tableaux, n binomials).
    width = 8*((((factorial(n)<<n).bit_length()+1)+7)//8)
    base = 1<<width
    count = K*(R+1)
    bits = width*count
    mask = (1<<bits)-1
    bias = (base//2)*(mask//(base-1))
    @cache
    def F(p,rho):
        # Evaluate in Z/(2^bits), q=base, t=base^K. Every hook
        # denominator is odd, even if it later vanishes at t=q^(-d).
        if not rho:
            x = 1
            for i,j in cells(p):
                x = ((x << (width*j)) - (x << (width*K*(i+1)))) & mask
            return x
        total = 0
        for v,factors in transitions(p,rho[0]):
            x = F(v,rho[1:])
            for a,b,e in factors:
                shift = width*(a+K*b)
                assert shift > 0
                for _ in range(abs(e)):
                    if e>0:
                        x = (x-(x<<shift)) & mask
                    else:
                        h = shift
                        while h<bits:
                            x = (x+(x<<h)) & mask
                            h *= 2
            total += x
        return total & mask
    out = {}
    for lam in targets:
        value = sum(c*F(mu,rho) for rho,c in extraction(lam))
        raw = ((value+bias)&mask).to_bytes(bits//8,'little')
        width8 = width//8
        coeff = {}
        for k in range(count):
            z = int.from_bytes(raw[k*width8:(k+1)*width8],'little') - base//2
            if z:
                coeff[k%K,k//K] = z
        out[lam] = coeff
    F.cache_clear()
    return out, R

def normalized(f,n,R,d):
    if not f:
        return []
    x = [0]*(1+max(a+(R-b)*d for a,b in f))
    for (a,b),z in f.items():
        x[a+(R-b)*d] += (-1)**n*z
    for _ in range(n):
        x = list(accumulate(x))
    assert not any(x[-n:]), "nonexact division by (q-1)^n"
    return x[:-n]

@cache
def character(lam,cycle):
    if not cycle:
        return int(not lam)
    k,L = cycle[0],len(lam)
    beta = tuple(v+L-1-i for i,v in enumerate(lam))
    val = 0
    for i,h in enumerate(beta):
        if h<k or h-k in beta:
            continue
        new = sorted(beta[:i]+(h-k,)+beta[i+1:],reverse=True)
        nu = tuple(v+i+1-L for i,v in enumerate(new) if v+i+1>L)
        val += (-1)**sum(h-k < u < h for u in beta)*character(nu,cycle[1:])
    return val

def gram_reference(n):
    # Independent exact scalar cross-check from (2.1), at q=2,t=3.
    ps = sorted(parts(n))
    w = []
    for cyc in ps:
        z = prod(a**k*factorial(k) for a,k in Counter(cyc).items())
        w.append(prod((Fraction(2**a-1,3**a-1) for a in cyc),start=Fraction(1,z)))
    chars = [[character(p,c) for c in ps] for p in ps]
    ref = {}
    orth, schurs, norms = [], [], []
    for i,p in enumerate(ps):
        v = list(chars[i])
        s = [0]*i+[1]
        for j in range(i):
            m = sum(x*y*z for x,y,z in zip(chars[i],orth[j],w))/norms[j]
            if m:
                v = [x-m*y for x,y in zip(v,orth[j])]
                for k,y in enumerate(schurs[j]):
                    s[k] -= m*y
        orth.append(v)
        schurs.append(s)
        norms.append(sum(x*x*z for x,z in zip(v,w)))
        hook = prod(1-2**a*3**(l+1) for a,l in cells(p).values())
        ref[p] = dict(zip(ps,(x*hook for x in s)))
    return ref

def run():
    start = monotonic()
    stats = Counter()
    for n in list(range(2,11))+list(range(12,19)):
        small = n<=10
        targets = [p for p in parts(n) if 1<=n-len(p)<=4]
        shapes = sorted(parts(n),key=lambda p:(-len(set(p)),p))
        if not small:
            shapes = [p for p in shapes if p[0]>=3 and p[1:2] and p[1]>=2]
            if n>=15:
                shapes = shapes[:12]
        ref = gram_reference(n) if small else None
        ds = sorted(set(range(1,n+2))|{2*n+1})
        local = Counter()
        for mu in shapes:
            fs,R = numerators(mu,targets)
            for lam,f in fs.items():
                if small:
                    actual = sum(z*2**a*3**b for (a,b),z in f.items())
                    assert actual == ref[mu].get(lam,0), (mu,lam,actual,ref[mu].get(lam,0))
                    local['gram'] += 1
                local['pairs'] += 1
                for d in ds:
                    v = normalized(f,n,R,d)
                    local['checks'] += 1
                    if any(v):
                        local['nonzero'] += 1
                        if any(a==d*(l+1) for a,l in cells(mu).values()):
                            local['surviving_at_zero_diagonal'] += 1
                    if v and min(v)<0:
                        j = next(i for i,c in enumerate(v) if c<0)
                        print("NEGATIVE",mu,lam,d,"Laurent degree",j-d*R,"coefficient",v[j],flush=True)
                        return
                    if (mu,lam,d)==((3,2,1),(2,2,1,1),1):
                        assert [(i,c) for i,c in enumerate(v) if c]==list(enumerate((1,6,10,6,1),2))
                    if (mu,lam,d)==((5,4,2,1),(3,2,2,1,1,1,1,1),1):
                        print("example",mu,lam,"shift",R,"nonzero range and ends",
                              [(i,c) for i,c in enumerate(v) if c][:4],
                              [(i,c) for i,c in enumerate(v) if c][-4:],flush=True)
        stats.update(local)
        print("n",n,"shapes",len(shapes),dict(local),"elapsed",round(monotonic()-start,1),flush=True)
        if monotonic()-start>210:
            break
    print("TOTAL",dict(stats),flush=True)

run()
```
