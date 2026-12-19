```python
from itertools import combinations
from math import factorial, prod
from time import monotonic
from ctypes.util import find_library
from importlib.util import find_spec

print("arithmetic libraries:", find_library("gmp"),
      {m: bool(find_spec(m)) for m in ("gmpy2", "flint")}, flush=True)

splits = []
for J in combinations(range(6), 3):
    I = tuple(i for i in range(6) if i not in J)
    splits.append((*I, *J, (-1)**(1+sum(J))))

def parts(n, cap, length):
    if length == 1:
        if n <= cap:
            yield (n,)
    else:
        for i in range((n+length-1)//length, min(n,cap)+1):
            for tail in parts(n-i, i, length-1):
                yield (i,)+tail

def scan(b):
    B = 1 << 64
    assert 20*(b+8)**8 < B//4
    rep = [(B**i-1)//(B-1) for i in range(b+10)]
    V = {(r,s): rep[r]*rep[s]*rep[r+s]
         for r in range(1,b+6) for s in range(1,b+7-r)}
    sq = [v*v for v in rep]
    dc, D = 4*b+10, b*b+7*b+2
    unit = (B**(dc+1)-1)//(B-1)
    H = unit << 63
    offset = 64*(b+15)
    low = (1 << offset)-1
    # The full product is F times the signed alternant core.
    # For b>=2, cancel [5],[2] and replace [6]/(1+q^3) by [3].
    indices = [3]+list(range(3,b+1))+list(range(7,b+5))
    Q1 = factorial(b)*factorial(b+4)//24
    width = max(8, ( (20*(b+8)**8*Q1).bit_length()+9)//8)
    base = 1 << (8*width)
    U = [(base**i-1)//(base-1) for i in range(b+10)]
    Q = prod(U[1:b+1])*prod(U[5:b+5])
    den = U[5]*U[2]*(1+base**3)
    if b>=2:
        F = prod(U[i] for i in indices)
        assert Q == den*F
        fdeg = sum(i-1 for i in indices)
        assert fdeg+dc == D
    unitfull = (base**(D+1)-1)//(base-1)
    HF = unitfull*(base//2)
    seen = zeros = mixed = corebad = coregaps = fullgaps = delayed = expanded = 0
    sample = None
    clock = monotonic()
    for lam in parts(2*b+1,b+1,6):
        x = tuple(lam[i]+5-i for i in range(6))
        plus = minus = 0
        first = 9999
        for i,j,k,l,m,n,sign in splits:
            e = x[l]+x[m]+x[n]
            h = b+8-e
            if h<=0:
                continue
            shift = x[j]+2*x[k]+x[m]+2*x[n]+e
            v = V[x[i]-x[j],x[j]-x[k]]*V[x[l]-x[m],x[m]-x[n]]
            term = (v*sq[h]) << (64*shift)
            if sign == 1:
                plus += term
            else:
                minus += term
            first = min(first,shift-b-15)
        seen += 1
        mixed += bool(plus and minus)
        acc = plus-minus
        assert acc & low == 0
        raw = acc >> offset
        assert 0 <= raw+H < B**(dc+1) and not ((raw+H) & unit), (b,lam,"degree/parity")
        core = raw//2
        if not core:
            zeros += 1
            continue
        bad = ((core+H)&H) != H
        corebad += bad
        lo = ((core & -core).bit_length()-1)//64
        delayed += lo>first
        if not bad:
            hi = (core.bit_length()-1)//64
            ones = ((B**(hi-lo+1)-1)//(B-1)) << (64*lo)
            gapped = ((core-ones+H)&H)!=H
            coregaps += gapped
            if b>=2:
                assert lo+hi+fdeg==D
        want_sample = b==40 and lam==(30,21,15,8,5,2)
        # Exact factored products suffice when both factors have positive
        # interval support. Expand literally for the small controls, for
        # every exceptional core, and for the selected large example.
        if b<=16 or bad or gapped or want_sample or lam[:2]==(b+1,b):
            coords = [(((core+H) >> (64*d)) & (B-1)) - B//2 for d in range(dc+1)]
            widecore = sum(v << (8*width*j) for j,v in enumerate(coords) if v)
            if b>=2:
                C = widecore*F
            else:
                C,r = divmod(widecore*Q,den)
                assert not r
            expanded += 1
            assert 0 <= C+HF < base**(D+1)
            if ((C+HF)&HF)!=HF:
                for d in range(D+1):
                    c = (((C+HF) >> (8*width*d)) & (base-1))-base//2
                    if c<0:
                        print("FULL NEGATIVE",b,lam,d,c,flush=True)
                        raise SystemExit
            L = ((C & -C).bit_length()-1)//(8*width)
            T = (C.bit_length()-1)//(8*width)
            assert L+T==D
            strip = ((base**(T-L+1)-1)//(base-1)) << (8*width*L)
            fullgaps += ((C-strip+HF)&HF)!=HF
            if lam[:2]==(b+1,b):
                assert C==U[3]*prod(U[3:b+3])*prod(U[7:b+7])
            if want_sample:
                sample = (lam, first, L, T, coords[L],
                          (C >> (8*width*(D//2))) & (base-1))
    row = (seen,zeros,mixed,corebad,coregaps,fullgaps,delayed,expanded)
    print(b,*row,round(monotonic()-clock,2),sample or "",flush=True)
    return row

print("b shapes zero mixed negativeCore gappedCore gappedFull delayedNonzero expanded seconds sample")
rows = [scan(b) for b in range(1,41)]
print("TOTAL",*(sum(col) for col in zip(*rows)),flush=True)
```
