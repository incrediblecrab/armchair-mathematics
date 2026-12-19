```python
from collections import Counter
from functools import cache
from itertools import product, permutations, accumulate
from math import factorial, prod
import gc
import numpy as np
from sympy import isprime, primitive_root

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((h,) + t for h in range(min(n, cap), 0, -1)
                 for t in parts(n-h, h))

@cache
def dom(a, b):
    return sum(a) == sum(b) and all(
        sum(a[:i]) >= sum(b[:i]) for i in range(1, len(a)+1))

def conj(a):
    return tuple(sum(h >= j for h in a) for j in range(1, a[0]+1))

@cache
def elem(r):
    return {b: (-1)**(r-len(b))*factorial(len(b)) //
            prod(factorial(i) for i in Counter(b).values())
            for b in parts(r, r)}

def jt(lam, dual):
    a = conj(lam) if dual else lam
    out = Counter()
    for perm in permutations(range(len(a))):
        sizes = tuple(a[i]-i+v for i,v in enumerate(perm))
        if min(sizes) < 0:
            continue
        sign = (-1)**sum(v>w for i,v in enumerate(perm) for w in perm[i+1:])
        if not dual:
            out[tuple(sorted(filter(bool, sizes), reverse=True))] += sign
            continue
        work = {(): sign}
        for r in sizes:
            nxt = Counter()
            for b,v in work.items():
                for c,w in elem(r).items():
                    nxt[tuple(sorted(b+c, reverse=True))] += v*w
            work = nxt
        out.update(work)
    return {b:v for b,v in out.items() if v}

def cells(a):
    for i,h in enumerate(a):
        for j in range(1,h+1):
            yield h-j, sum(u>=j for u in a[i+1:])

@cache
def branches(a, r, K):
    out = []
    for v in product(*(range(low,high+1) for low,high in zip(a[1:]+(0,),a))):
        if sum(a)-sum(v) != r:
            continue
        cols = {j for u,h in zip(v,a) for j in range(u+1,h+1)}
        sig = Counter()
        for i,(u,h) in enumerate(zip(v,a)):
            if u == h:
                continue
            for j in range(1,u+1):
                if j in cols:
                    continue
                leg = sum(w >= j for w in v[i+1:])
                old, new = u-j, h-j
                sig[old+K*(leg+1)] += 1
                sig[new+1+K*leg] += 1
                sig[old+1+K*leg] -= 1
                sig[new+K*(leg+1)] -= 1
        out.append((tuple(filter(bool,v)),tuple(sorted((i,h) for i,h in sig.items() if h))))
    return out

def geometric(x, L, p):
    a = [1]*L
    for i in range(1,L):
        a[i] = a[i-1]*x % p
    return np.array(a,dtype=np.int64)

def residues(mu, K, rows, D, L, p):
    g = int(primitive_root(p))
    omega = pow(g,(p-1)//L,p)
    nodes = (g*geometric(omega,L,p)) % p
    one = np.ones(L,dtype=np.int64)
    def power(v,n):
        ans = one
        while n:
            if n&1:
                ans = (ans*v)%p
            v = (v*v)%p
            n //= 2
        return ans
    @cache
    def factor(i, inv):
        f = (1-power(nodes,i))%p
        assert np.all(f)
        return power(f,p-2) if inv else f
    @cache
    def weight(sig):
        w = one
        for i,h in sig:
            f = factor(i,h<0)
            for _ in range(abs(h)):
                w = (w*f)%p
        return w
    @cache
    def mon(a,b):
        if a==b:
            return one
        s = np.zeros(L,dtype=np.int64)
        for v,sig in branches(a,b[0],K):
            if dom(v,b[1:]):
                s = (s+weight(sig)*mon(v,b[1:]))%p
        return s
    hook = one
    for a,l in cells(mu):
        hook = (hook*factor(a+K*(l+1),False))%p
    bits = L.bit_length()-1
    rev = [int(format(i,'0%db'%bits)[::-1],2) for i in range(L)]
    stages = [(h,geometric(pow(omega,-L//(2*h),p),h,p))
              for h in (1<<i for i in range(bits))]
    scale = geometric(pow(g,-1,p),L,p)*pow(L,-1,p)%p
    ans = []
    for row in rows:
        s = np.zeros(L,dtype=np.int64)
        for b,c in row.items():
            s = (s+(c%p)*mon(mu,b))%p
        z = ((s*hook)%p)[rev]
        for h,tw in stages:
            blocks = z.reshape(-1,2*h)
            u = blocks[:,:h].copy()
            v = (blocks[:,h:]*tw)%p
            blocks[:,:h] = (u+v)%p
            blocks[:,h:] = (u-v)%p
        z = (z*scale)%p
        assert not z[D+1:].any()
        ans.append(z[:D+1].tolist())
    mon.cache_clear()
    weight.cache_clear()
    factor.cache_clear()
    return ans

def numerators(mu, targets, K):
    n = sum(mu)
    A = sum(a for a,l in cells(mu))
    B = sum(l+1 for a,l in cells(mu))
    D = A+K*B
    L = 1<<D.bit_length()
    rows = [{b:c for b,c in jt(lam,len(lam)>5).items() if dom(mu,b)}
            for lam in targets]
    # (2.5): at most 2^n times the multinomial many superfillings per content.
    bound = max(sum(abs(c)*(factorial(n)//prod(factorial(h) for h in b))
                    for b,c in row.items()) for row in rows) * 2**n
    m, M = (950000000-1)//L, 1
    crt = [[0]*(D+1) for _ in rows]
    primes = []
    while M <= 2*bound:
        while not isprime(m*L+1):
            m -= 1
        p = m*L+1
        m -= 1
        primes.append(p)
        res = residues(mu,K,rows,D,L,p)
        inv = pow(M,-1,p)
        for old,new in zip(crt,res):
            for d,z in enumerate(new):
                old[d] += M*(((z-old[d])*inv)%p)
        M *= p
        gc.collect()
    print("CRT",mu,K,"nodes",L,"primes",primes,"absolute bound",bound,flush=True)
    return [[z if 2*z<M else z-M for z in row] for row in crt]

def decode(raw,A,B,K,r,n):
    J = r*(r+1)//2
    assert A-J < K and not any(raw[:J])
    a = raw[J:].copy()
    for j in range(1,r+1):
        gap = K-j
        for d in range(gap,len(a)):
            a[d] += a[d-gap]
    assert not any(a[A-J+K*(B-r)+1:])
    tab = {(d%K,d//K):v for d,v in enumerate(a) if v}
    assert all(i<=A-J and h<=B-r for i,h in tab)
    for j in range(1,r+1):
        z = Counter()
        for (i,h),v in tab.items():
            z[i+j,h] += v
            z[i,h+1] -= v
        tab = {key:v for key,v in z.items() if v}
    check = [0]*len(raw)
    for (i,h),v in tab.items():
        assert i<=A and h<=B and tab.get((A-i,B-h),0)==(-1)**n*v
        check[i+K*h] += v
    assert check==raw
    return tab

def finite_and_tail(mu, lam, tab, A, B, r):
    n = sum(mu)
    W = A
    start = 2*W+1
    sums = {}
    pos = zero = holes = 0
    ident = []
    first = None
    for k in range(1,start+n+1):
        a = [0]*(A+k*B+1)
        for (i,j),v in tab.items():
            a[i+k*j] += v
        for _ in range(n):
            a = list(accumulate(a))
        assert not any(a[-n:])
        a = a[:-n]
        assert a==a[::-1]
        if k<=r or (k==1 and lam!=mu):
            assert not any(a)
        if k<start:
            pos += sum(v>0 for v in a)
            zero += a.count(0)
            occupied = [i for i,v in enumerate(a) if v]
            if not occupied:
                ident.append(k)
            else:
                holes += a[occupied[0]:occupied[-1]+1].count(0)
                if first is None:
                    d = (len(a)-1)//2
                    first = (k,occupied[0],d,a[d])
        if min(a)<0:
            d = next(d for d,v in enumerate(a) if v<0)
            print("NEGATIVE CANDIDATE",mu,lam,k,d,a[d],flush=True)
            return
        if k>=start:
            sums[k] = a
    def val(k,d):
        a = sums[k]
        return a[d] if 0<=d<len(a) else 0
    wc, gcnt = [0,0,0], [0,0,0]
    def count(counts,x):
        counts[0 if x<0 else 1 if x==0 else 2] += 1
    for j in range(B+1):
        for u in range(-W,W+1):
            v = [val(k,j*k+u) for k in range(start,start+n)]
            while v:
                count(wc,v[0])
                v = [b-a for a,b in zip(v,v[1:])]
    for j in range(B):
        grid = [[val(start+1+x+y,j*(start+1+x+y)+W+1+x)
                 for y in range(n-x)] for x in range(n)]
        while grid:
            v = grid[0]
            while v:
                count(gcnt,v[0])
                v = [b-a for a,b in zip(v,v[1:])]
            grid = [[b-a for a,b in zip(v,w)] for v,w in zip(grid,grid[1:])]
    print("TARGET",lam,"terms",len(tab),"finite(+ 0)",(pos,zero),
          "zero k",ident,"holes",holes,"first(k,lo,mid,value)",first,
          "tail differences(- 0 +)",wc,gcnt,flush=True)

def run(mu, targets, K, r):
    A = sum(a for a,l in cells(mu))
    B = sum(l+1 for a,l in cells(mu))
    print("BEGIN",mu,"targets",len(targets),"K,r,A,B",K,r,A,B,flush=True)
    raws = numerators(mu,targets,K)
    for lam,raw in zip(targets,raws):
        if r:
            assert sum(lam[:r]) < mu[0] <= sum(lam[:r+1])
        tab = decode(raw,A,B,K,r,sum(mu))
        finite_and_tail(mu,lam,tab,A,B,r)
    branches.cache_clear()

mu = (6,4,3,1)
skip = {(4,3,3,2,2),(4,4,2,2,2)}
short = [b for b in parts(14,6) if len(b)<=5 and dom(mu,b) and b not in skip]
run(mu,short,25,0)
run(mu,[(2,2)+(1,)*10],19,3)
run((8,5,2),[(2,2)+(1,)*11],25,5)
run((11,4,3,1),[(3,2)+(1,)*14],37,7)
```
