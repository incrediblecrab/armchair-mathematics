```python
from itertools import combinations
from math import factorial, prod
from time import monotonic

# A triple of columns J goes to the zA block of the alternant.
splits = []
for J in combinations(range(6), 3):
    I = tuple(i for i in range(6) if i not in J)
    splits.append((*I, *J, (-1)**(1 + sum(J))))

def shapes(n, cap, slots):
    if slots == 1:
        if n <= cap:
            yield (n,)
        return
    for a in range((n + slots - 1)//slots, min(n, cap) + 1):
        for t in shapes(n-a, a, slots-1):
            yield (a,) + t

def scan(b):
    # For b>=2 the common multiplier Q/([5][2](1+q^3)) is
    # coefficientwise positive: use [5], [2], and [6]/(1+q^3)=[3].
    # Bound absolute coefficients before packing, not just evaluations.
    Q1 = factorial(b)*factorial(b+4)//24
    bound = 20*(b+8)**8*Q1
    w = max(64, 8*((bound.bit_length()+9)//8))
    B = 1 << w
    D = b*b + 7*b + 2
    H = ((1 << (w*(D+1)))-1)//(B-1) << (w-1)
    dc = 4*b+10
    Hc = ((1 << (w*(dc+1)))-1)//(B-1) << (w-1)
    rep = [((1 << (j*w))-1)//(B-1) for j in range(b+10)]
    sq = [a*a for a in rep]
    V = {(r,s):rep[r]*rep[s]*rep[r+s]
         for r in range(1,b+7) for s in range(1,b+7-r)}
    Q = prod(rep[1:b+1])*prod(rep[5:b+5])
    den = rep[5]*rep[2]*(1+B**3)
    fac, rem = divmod(Q, den)
    if b >= 2:
        assert rem == 0
    diag = rep[3]*prod(rep[3:b+3])*prod(rep[7:b+7])
    pad = w*(b+15)+1
    lowmask = (1 << pad)-1
    total = zero = core_neg = gaps = mixed = 0
    example = None
    clock = monotonic()
    for lam in shapes(2*b+1, b+1, 6):
        x = tuple(lam[i]+5-i for i in range(6))
        acc = 0
        plus = minus = False
        for i,j,k,l,m,n,sgn in splits:
            e = x[l]+x[m]+x[n]
            h = b+8-e
            if h <= 0:
                continue
            # h_{h-2}(1,q,1/q)+h_{h-1}(1,q,1/q)=q^(1-h)[h]^2.
            shift = x[j]+2*x[k]+x[m]+2*x[n]+e
            v = V[x[i]-x[j], x[j]-x[k]] * V[x[l]-x[m], x[m]-x[n]]
            term = (v*sq[h]) << (w*shift)
            if sgn == 1:
                acc += term
                plus = True
            else:
                acc -= term
                minus = True
        assert acc & lowmask == 0
        core = acc >> pad
        if b >= 2:
            C = core*fac
        else:
            C, r = divmod(core*Q, den)
            assert r == 0
        if lam[:2] == (b+1,b):
            assert C == diag, (b,lam,"diagonal normalization")
        total += 1
        mixed += plus and minus
        core_neg += ((core+Hc) & Hc) != Hc
        if ((C+H) & H) != H:
            for d in range(D+1):
                c = (((C+H) >> (w*d)) & (B-1)) - B//2
                if c < 0:
                    print("FULL NEGATIVE", b, lam, d, c, flush=True)
                    return False
        if not C:
            zero += 1
        else:
            lo = ((C & -C).bit_length()-1)//w
            hi = (C.bit_length()-1)//w
            assert hi+lo == D
            ones = (((1 << (w*(hi-lo+1)))-1)//(B-1)) << (w*lo)
            gaps += ((C-ones+H) & H) != H
            if b in (1, 8, 16) and plus and minus and example is None:
                example = (lam, lo, hi, (C >> (w*lo)) & (B-1),
                           (C >> (w*(D//2))) & (B-1))
    print(b, total, zero, mixed, core_neg, gaps, round(monotonic()-clock,3),
          example or "", flush=True)
    return True

print("b shapes zero mixed_sign_shapes negative_cores gapped_full seconds example(lambda,lo,hi,first,middle)")
for b in range(1,17):
    if not scan(b):
        break
```
