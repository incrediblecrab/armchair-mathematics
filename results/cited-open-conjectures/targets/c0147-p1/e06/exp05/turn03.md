```python
from collections import Counter
from functools import cache
from itertools import permutations
from math import comb, factorial

def direct_layers(r):
    mu, lam = (7,)*r + (3,)*r + (2,)*r, (3,)*(4*r)
    l, n = len(lam), sum(mu)
    # By (2.5) and the l-variable alternant, every individual signed
    # coefficient is bounded by B. Balanced base-Q decoding is exact.
    B = factorial(l) * (2*l)**n
    Q = 1 << (B.bit_length()+2)
    qp = [Q**a for a in range(mu[0]+2)]

    @cache
    def strips(s, d):
        out = []
        def rec(i, left, prefix):
            if i == len(s):
                if left == 0:
                    out.append(tuple(x for x in prefix if x))
                return
            lo = s[i+1] if i+1 < len(s) else 0
            for cut in range(min(left,s[i]-lo)+1):
                rec(i+1, left-cut, prefix+(s[i]-cut,))
        rec(0,d,())
        return out

    @cache
    def branching(s,v):
        # Constant term and logarithmic first derivative of (22)
        # at (q,t)=(Q,0). Cells in the product have unchanged leg.
        num = den = 1
        log1 = 0
        for i,b in enumerate(v):
            if s[i] == b:
                continue
            for j in range(1,b+1):
                leg = sum(w >= j for w in v[i+1:])
                if sum(w >= j for w in s[i+1:]) != leg:
                    continue
                a,A = b-j,s[i]-j
                if leg == 0:
                    num *= qp[A+1]-1
                    den *= qp[a+1]-1
                    log1 += qp[A]-qp[a]
                elif leg == 1:
                    log1 += qp[a+1]-qp[A+1]
        z,rem = divmod(num,den)
        assert not rem
        return z,log1

    @cache
    def mono(s,w):
        if s == w:
            return 1,0
        if len(s)>len(w) or any(sum(s[:i])<sum(w[:i]) for i in range(1,len(s)+1)):
            return 0,0
        u = v = 0
        for p in strips(s,w[0]):
            a,b = mono(p,w[1:])
            if a or b:
                z,log1 = branching(s,p)
                u += z*a
                v += z*(b+log1*a)
        return u,v

    mult = Counter()
    for perm in permutations(range(l)):
        w = [lam[i]+perm[i]-i for i in range(l)]
        if min(w)>=0:
            inv = sum(x>y for i,x in enumerate(perm) for y in perm[i+1:])
            mult[tuple(sorted(filter(None,w),reverse=True))] += (-1)**inv
    U = V = 0
    for w,c in mult.items():
        if c:
            a,b = mono(mu,w)
            U += c*a
            V += c*b
    V -= U*sum(qp[a] for i,m in enumerate(mu)
               for a in range(m-(mu[i+1] if i+1<len(mu) else 0)))

    def decode(z):
        out = []
        while z:
            a = z % Q
            if 2*a>Q:
                a -= Q
            assert abs(a)<=B
            out.append(a)
            z = (z-a)//Q
        return tuple(out)
    return decode(U),decode(V)

expected = {
    1: ((0,)*5+(1,1,2,1,3,2,1,0,1),
        (0,)*3+(-1,-2,-7,-12,-15,-15,-15,-9,-5,-2,-1)),
    2: ((0,)*10+(1,1,3,3,7,7,9,8,10,7,6,3,3,2,1,0,1),
        (0,)*8+(-1,-3,-11,-21,-36,-50,-65,-68,-67,-58,-47,-30,-20,-12,-7,-4,-2,-1,-1))
}
for r in (1,2):
    f,g = direct_layers(r)
    assert (f,g)==expected[r]
    n = 12*r
    h = next(i for i,v in enumerate(g) if v)
    k = max(3,h+1)
    def L(a,j):
        return sum(c*comb(n-1+j-i,n-1) for i,c in enumerate(a) if i<=j)
    a,b = L(f,k+h),L(g,h)
    print("Both full layers agree by independent horizontal branching and alternant:",
          "r",r,"first affected offset",h,"worst k",k,"d",k+h,
          "normalized contributions",a,b,"sum",a+b,flush=True)
```
