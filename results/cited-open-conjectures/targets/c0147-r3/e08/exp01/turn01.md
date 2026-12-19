```python
from functools import cache
from itertools import accumulate
from math import prod, factorial
from collections import Counter
import sympy as sp

def parts(n, cap=None):
    if not n:
        yield ()
        return
    for a in range(min(n, n if cap is None else cap), 0, -1):
        for tail in parts(n-a, a):
            yield (a,) + tail

def cells(mu):
    return [(j, a-j+2*(1+sum(x >= j for x in mu[i+1:])))
            for i, a in enumerate(mu) for j in range(1, a+1)]

def qint(x, a):
    return a if x == 1 else (x**a-1)//(x-1)

@cache
def splits(total, caps):
    if not caps:
        return ((),) if total == 0 else ()
    return tuple((a,)+b for a in range(min(total, caps[0])+1)
                 for b in splits(total-a, caps[1:]))

def dominated(g, nu):
    return all(a <= b for a,b in zip(accumulate(g+(0,)*len(nu)),
                                      accumulate(nu+(0,)*len(g))))

def small_W(nu):
    # W_gamma = [m_gamma] L_nu P_nu. The kernel of (2.1) at t=q^2
    # makes g_beta dual to m_beta, with g_j=[z^j] prod_i
    # ((1-z*x_i)(1-q*z*x_i))^(-1). Solve in the dual span beta >=lex nu.
    n = sum(nu)
    ps = list(parts(n))
    top = ps[:ps.index(nu)+1]
    gs = [g for g in ps if len(g) <= 5 and dominated(g, nu)]
    hooks = [h for _,h in cells(nu)]
    H = sum(h-1 for h in hooks)
    vals = {g:[] for g in gs}
    for x in range(H+2):
        Q = [qint(x,j+1) for j in range(n+1)]
        @cache
        def entry(beta, gamma):
            if not gamma:
                return int(not beta)
            ans = 0
            for v in splits(gamma[0], beta):
                tail = tuple(sorted((a-b for a,b in zip(beta,v) if a>b),
                                    reverse=True))
                ans += prod(Q[b] for b in v)*entry(tail, gamma[1:])
            return ans
        A = sp.Matrix([[entry(b,g) for b in top] for g in top])
        u = A.inv()[:, -1] * prod(qint(x,h) for h in hooks)
        for g in gs:
            z = sum(c*entry(b,g) for c,b in zip(u,top))
            assert z.is_Integer
            vals[g].append(int(z))
        entry.cache_clear()
    W = {}
    for g, v in vals.items():
        p = [0]*(H+1)
        fall = [1]
        for j in range(H+1):
            c, rem = divmod(v[0], factorial(j))
            assert not rem
            for i,a in enumerate(fall):
                p[i] += c*a
            fall = [a-j*b for a,b in zip([0]+fall,fall+[0])]
            v = [b-a for a,b in zip(v,v[1:])]
        assert v == [0] and p[0] > 0
        W[g] = p
    return W

def experiment(r, m, nu, W):
    mu = tuple(m+a for a in nu+(0,)*(r-len(nu)))
    S, v0 = m+2*r-1, r*(r-1)//2
    hs = cells(mu)
    H = sum(h-1 for _,h in hs)
    kh = [h for j,h in hs if 2 <= j <= m]
    # K is the rectangle's cell product with the first column omitted.
    # Check K*T_mu=L explicitly below, where T uses [hi-lo] and q^(-v0).
    bound = max(prod(h for _,h in hs),
                prod(kh)*prod(range(1,2*r,2))*(S+nu[0])**r
                *max(sum(map(abs,p)) for p in W.values()))
    b = 8*((bound.bit_length()+2+7)//8)
    B = 1 << b
    K = prod(qint(B,h) for h in kh)
    L = prod(qint(B,h) for _,h in hs)
    den = (B-1)**r
    pairs = {}
    for d in range(nu[0]+1):
        a = S+d
        pairs[d] = [(lo,(1<<lo)|(1<<(a-lo)),
                     (1<<(a-lo))-(1<<(lo+1)), b*(a-2*lo))
                    for lo in range((a+1)//2)]
    data = {}
    for g,p in W.items():
        if len(g)>r:
            continue
        ds = g+(0,)*(r-len(g))
        w = sum(a << (b*i) for i,a in enumerate(p))
        def walk(i, used, lows, sign, packed, prev):
            if i == r:
                v = lows-v0
                x = packed << (b*v)
                if sign:
                    x = -x
                rec = data.get(used)
                if rec is None:
                    data[used] = [x,v,0 if sign else p[0],p[0] if sign else 0]
                else:
                    rec[0] += x
                    if v < rec[1]:
                        rec[1:] = [v,0,0]
                    if v == rec[1]:
                        rec[2+sign] += p[0]
                return
            same = i and ds[i]==ds[i-1]
            for lo,mask,inside,shift in pairs[ds[i]]:
                if used & mask or (same and lo <= prev):
                    continue
                walk(i+1, used|mask, lows+lo,
                     sign ^ ((used & inside).bit_count() & 1),
                     (packed << shift)-packed, lo)
        walk(0,0,0,0,w,-1)
    diag = sum(1 << (a+2*r-i-1)
               for i,a in enumerate(mu+(0,)*r))
    assert K*data[diag][0] == L*den
    unit = ((1 << (b*(H+1)))-1)//(B-1)
    guard = unit << (b-1)
    def shape(mask):
        e = [i for i in reversed(range(mask.bit_length())) if mask>>i & 1]
        return tuple(a for j,x in enumerate(e) if (a:=x-2*r+j+1))
    stats, best = Counter(), None
    for mask,(raw,v,pos,neg) in sorted(data.items(),
            key=lambda item: not (item[1][2] and item[1][3])):
        tied = bool(pos and neg)
        stats["generated"] += 1
        stats["tied"] += tied
        t, rem = divmod(raw,den)
        assert not rem
        X = K*t
        biased = X+guard
        assert 0 <= biased < 1 << (b*(H+1))
        negatives = guard ^ (biased & guard)
        if negatives:
            d = ((negatives & -negatives).bit_length()-1)//b
            c = ((biased >> (b*d)) & (B-1))-B//2
            print("NEGATIVE TO RECHECK", mu, shape(mask), 2, d, c, flush=True)
            raise ArithmeticError("independent verification required")
        if not X:
            stats["zero"] += 1
            stats["tied_zero"] += tied
            continue
        present = (biased-unit) & guard
        count = present.bit_count()
        first = ((present & -present).bit_length()-1)//b
        last = (present.bit_length()-1)//b
        assert first+last == H and first >= v
        stats["positive_digits"] += count
        stats["internal_gaps"] += last-first+1-count
        if tied:
            stats["tied_delayed_nonzero"] += first>v
            score = (first-v, min(pos,neg))
            if best is None or score > best[0]:
                coeff = lambda d: (X >> (b*d)) & (B-1)
                best = (score, mu, shape(mask), H, v, pos, neg, first,
                        tuple(coeff(d) for d in range(first,min(first+4,last+1))),
                        coeff(H//2))
    stats["not_generated"] = int(sp.partition(sum(mu)))-len(data)
    return stats,best

allstats, record = Counter(), None
for nu in [(4,2,1),(5,3,1)]:
    W = small_W(nu)
    print("W recovered", nu, "weights",len(W), flush=True)
    for r in (3,4,5):
        subtotal = Counter()
        for m in range(2,9):
            counts, example = experiment(r,m,nu,W)
            subtotal.update(counts)
            if example and (record is None or example[0]>record[0]):
                record = example
        allstats.update(subtotal)
        print("nu,r",nu,r,dict(subtotal),flush=True)
print("TOTAL",dict(allstats))
print("MAX FINITE DELAY: (score,mu,lambda,H,nominal_degree,plus,minus,"
      "actual_degree,first_coefficients,middle_coefficient)",record)
```
