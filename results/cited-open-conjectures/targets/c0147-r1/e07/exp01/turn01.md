```python
from collections import defaultdict
from functools import cache
from itertools import permutations
from math import prod
from time import monotonic
import sympy as S

q = S.symbols("q")
bits = 128
Q = 1 << bits
start = monotonic()

def digits(x):
    out = []
    while x:
        v = x % Q
        if v >= Q // 2:
            v -= Q
        out.append(v)
        x = (x - v) >> bits
    return out

def coeffs(p):
    return [int(x) for x in reversed(p.all_coeffs())]

def parts(n, cap, length):
    if not n:
        yield ()
    elif length:
        for i in range(min(n, cap), (n + length - 1) // length - 1, -1):
            for tail in parts(n-i, i, length-1):
                yield (i,) + tail

@cache
def strips(lam):
    L = len(lam)
    beta = [x+L-1-i for i,x in enumerate(lam)]
    occupied = set(beta)
    result = defaultdict(list)
    for i,x in enumerate(beta):
        for y in range(x):
            if y in occupied:
                continue
            b = beta.copy()
            b[i] = y
            b.sort(reverse=True)
            eta = tuple(t for j,z in enumerate(b) if (t := z-L+1+j))
            sign = (-1)**sum(y < z < x for z in beta)
            result[x-y].append((eta,sign))
    return sorted(result.items())

def run(k):
    # m21=p2*p1-p3, e3=(p1^3-3*p1*p2+2*p3)/6.
    f = [None] + [1/sum(q**(j*r) for j in range(k)) for r in (1,2,3)]
    u = S.cancel((f[1]*f[2]+f[3])/(f[1]**3/6+f[1]*f[2]/2+f[3]/3))
    B,A = [S.Poly(v,q,domain=S.ZZ) for v in S.fraction(u)]
    print("k", k, "P21=m21+u*e3, u =", u, flush=True)
    av,bv = int(A.eval(Q)),int(B.eval(Q))
    rnorm = 6*sum(map(abs,coeffs(A))) + sum(map(abs,coeffs(B)))
    assert max(rnorm,(3*k)**27)*rnorm*2**(6*k) < Q//2

    delta = {(0,0,0):1}
    for i,h in permutations(range(3),2):
        for j in range(k):
            new = defaultdict(int,delta)
            for e,v in delta.items():
                ee = list(e)
                ee[i] += 1
                ee[h] -= 1
                new[tuple(ee)] -= v << (bits*j)
            delta = {e:v for e,v in new.items() if v}
    R = {p:av for p in permutations((2,1,0))}
    R[(1,1,1)] = bv
    W = defaultdict(int)
    for p,r in R.items():
        for e,v in delta.items():
            w = tuple(sorted((x-y for x,y in zip(p,e)), reverse=True))
            W[w] += r*v
    norm = sum(w*R.get(p,0) for p,w in W.items())
    den0 = S.Poly.from_list(digits(norm)[::-1], q, domain=S.ZZ)
    print("cleared norm =", S.factor(den0.as_expr()), flush=True)

    @cache
    def one(lam):
        if len(lam)>k:
            return 0
        top = bot = 1
        for i,row in enumerate(lam):
            for j in range(row):
                arm,leg = row-j-1,sum(s>j for s in lam[i+1:])
                top *= (1 << (bits*(k+j-i))) - 1
                bot *= (1 << (bits*(arm+leg+1))) - 1
        z,rem = divmod(top,bot)
        assert not rem
        return z << (bits*sum(i*x for i,x in enumerate(lam)))

    # Euler differentiation in one block y*(1+...+q^(k-1)),
    # followed by Murnaghan-Nakayama for r*d/dp_r.
    def remove(lam,c,previous):
        total = 0
        for r,terms in strips(lam):
            if r>c:
                break
            v = 0
            for eta,sign in terms:
                x = previous(eta)
                v = v+x if sign==1 else v-x
            total += v+(v << (bits*r))
            if k==3:
                total += v << (2*bits*r)
        value,rem = divmod(total,c)
        assert not rem and value>=0
        return value

    @cache
    def two(lam,a):
        b = sum(lam)-a
        if sum(lam[k:])>b or len(lam)>2*k:
            return 0
        if not b:
            return one(lam)
        return remove(lam,b,lambda eta: two(eta,a))

    shapes,raw,jobs = {},{},defaultdict(list)
    for m in range(3,9):
        n = 3*m+3
        shapes[m] = [p for p in parts(n,m+2,3*k) if sum(p[:2])<=2*m+3]
        raw[m] = [0]*len(shapes[m])
        for offset,mult in W.items():
            a,b,c = (m+x for x in offset)
            if c>=0 and mult:
                jobs[a,b].append((m,c,mult))

    for (a,b),tasks in sorted(jobs.items()):
        @cache
        def three(lam):
            c = sum(lam)-a-b
            if sum(lam[2*k:])>c:
                return 0
            if not c:
                return two(lam,a)
            return remove(lam,c,three)
        for m,c,mult in tasks:
            for i,lam in enumerate(shapes[m]):
                raw[m][i] += mult*three(lam)
        three.cache_clear()

    for m in range(3,9):
        mu = (m+2,m+1,m)
        G = H = S.Poly(1,q,domain=S.ZZ)
        for i,row in enumerate(mu):
            for j in range(row):
                arm,leg = row-j-1,sum(s>j for s in mu[i+1:])
                G *= S.Poly.from_list([1]*(arm+1+k*leg),q,domain=S.ZZ)
                H *= S.Poly.from_list([1]*(arm+k*(leg+1)),q,domain=S.ZZ)
        D = H.degree()
        common = (G*A).gcd(den0)
        mul = coeffs((G*A).exquo(common))
        den = coeffs(den0.exquo(common))
        dnz = [(j,d) for j,d in enumerate(den) if d]
        pos = zero = neg = null = gaps = 0
        latest = (-1,)
        firstneg = None
        for lam,packed in zip(shapes[m],raw[m]):
            num = digits(packed)
            C = [0]*(D+1)
            if num:
                v = [0]*(len(mul)+len(num)-1)
                for i,x in enumerate(num):
                    if x:
                        for j,y in enumerate(mul):
                            v[i+j] += x*y
                for i in range(len(v)-len(den),-1,-1):
                    x,rem = divmod(v[i+len(den)-1],den[-1])
                    assert not rem
                    if x:
                        C[i] = x
                        for j,d in dnz:
                            v[i+j] -= x*d
                assert not any(v)
            assert C==C[::-1]
            if lam==mu:
                assert C==coeffs(H)
            half = C[:D//2+1]
            pos += sum(x>0 for x in half)
            zero += half.count(0)
            neg += sum(x<0 for x in half)
            if firstneg is None and min(half)<0:
                d = next(d for d,x in enumerate(half) if x<0)
                firstneg = (mu,lam,k,d,half[d])
            if not any(half):
                null += 1
            else:
                L = next(d for d,x in enumerate(half) if x)
                gaps += half[L:].count(0)
                latest = max(latest,(L,lam,C[L],C[D//2]))
        print(dict(m=m,k=k,D=D,targets=len(shapes[m]),positive=pos,zero=zero,
                   negative=neg,null_polynomials=null,interior_zeros_half=gaps,
                   latest_onset_shape_endpoint_midpoint=latest,
                   provisional_negative=firstneg,seconds=round(monotonic()-start,1)),
              flush=True)
    two.cache_clear()
    one.cache_clear()

for k in (2,3):
    run(k)
```
