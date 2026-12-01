```python
from math import comb, factorial, prod
from fractions import Fraction
from itertools import accumulate
from collections import Counter

N = 36
S = [[0]*(N+1) for _ in range(N+1)]
S[0][0] = 1
for b in range(1, N+1):
    for c in range(1, b+1):
        S[b][c] = c*S[b-1][c] + S[b-1][c-1]

def gamma(h):
    n = len(h)-1
    assert h == h[::-1]
    g = []
    for j in range(n//2+1):
        g.append(h[j] - sum(v*comb(n-2*i, j-i) for i,v in enumerate(g)))
    return g

def endpoints(m):
    # F* = H* (mu^rev)^sgn, so (F*)^(-1) H* = (zeta^rev)^sgn.
    # H[b] is the full Dowling polynomial, D[b] its loss per omitted mark.
    H, D, result = [[1]], [[0]], {}
    W = [1]
    for b in range(1, N+1):
        W = [(W[c-1] if c else 0) + ((1+m*c)*W[c] if c < b else 0)
             for c in range(b+1)]
        h, delta = [0]*(b+2), [0]*(b+2)
        for c in range(b):
            gap = b-c
            sign = (-1)**(gap+1)
            w = sign*W[c]
            # One distinguished unmarked singleton: forbid absorbing it alone,
            # or pass its omission upwards if it survives as a singleton.
            lost = sign*S[b-1][c]*m**(gap-1)
            passed = sign*S[b-1][c-1]*m**gap if c else 0
            for j,(hc,dc) in enumerate(zip(H[c], D[c])):
                v = w*hc
                e = lost*hc + passed*dc
                h[j] += v
                h[j+gap+1] -= v
                delta[j] += e
                delta[j+gap+1] -= e
        h = list(accumulate(h))[:b+1]
        h[b] += (-1)**b
        delta = list(accumulate(delta))[:b+1]
        assert h.pop() == 0
        if b == 1:
            # A zero-free single unmarked singleton cannot be an upper state
            # reached from ambient rank >=2 when c=1.
            delta = [0]
        else:
            assert delta.pop() == 0
        H.append(h)
        D.append(delta)
        if b >= 2:
            pair = [gamma([v-a*dv for v,dv in zip(h,delta)]) for a in (b,0)]
            for k,g in zip((0,b),pair):
                assert g[0] == ((b-1)*(m-1)+k)*prod(1+i*m for i in range(b-1))
            result[b] = pair
    return result

B = [endpoints(m) for m in range(2,N+3)]
old = {
    7:(93555,2232072,5416176,979200),
    8:(1486485,61629408,282808816,167867136),
    9:(24324300,1699988622,13411022368,17561954496,2079866880),
    10:(482431950,55608788208,707129209168,1705891728512,655355658240),
}
for r,g in old.items():
    k = r//2
    assert all(r*v == (r-k)*a+k*b for v,a,b in zip(g,*B[0][r]))
print("Independent upper-interval recursion matches all four previous samples.", flush=True)

def interpolate(vals):
    basis, coeff = [1], [0]*len(vals)
    for i in range(len(coeff)):
        q, rem = divmod(vals[0], factorial(i))
        assert not rem
        for j,v in enumerate(basis):
            coeff[j] += q*v
        vals = [b-a for a,b in zip(vals,vals[1:])]
        basis = [x-i*y for x,y in zip([0]+basis,basis+[0])]
    return coeff

def exact_grid(r, columns, sub=8):
    d = len(columns[0])-1
    assert all(p[0]>0 and p[-1]>0 for p in columns)
    groups = [(1, [])]
    for e in range(-2*r, 11):
        for j in range(sub):
            x = Fraction((sub+j) << max(e,0), sub << max(-e,0))
            a,b = -x.numerator,x.denominator
            weights = [a**i*b**(d-i) for i in range(d+1)]
            def sig(p):
                y = sum(v*w for v,w in zip(p,weights))
                return (y>0)-(y<0)
            s = sig(columns[0])
            if s and all(sig(p)==s for p in columns[1:]):
                if groups[-1][0] != s:
                    groups.append((s,[]))
                groups[-1][1].append(x)
    if groups[-1][0] != (-1)**d:
        groups.append(((-1)**d,[]))
    if len(groups) != d+1:
        return None, len(groups)-1
    return [-min(xs,key=lambda x:(x.numerator+x.denominator,x)) for s,xs in groups[1:-1]], d

stats = Counter()
for r in range(7,N+1):
    cols = []
    for end in (0,1):
        A = [interpolate(list(v)) for v in zip(*(sample[r][end] for sample in B[:r]))]
        assert [sum(a*r**i for i,a in enumerate(p)) for p in A] == B[r][r][end]
        cols.extend(zip(*A))
    cuts, changes = exact_grid(r, cols)
    certified = cuts is not None
    stats[certified] += r+1
    if not certified or r in (11,12,16,20,24,28,32,36):
        print("r",r,"gamma degree",(r-1)//2,"common sign changes",changes,
              "cuts",None if cuts is None else list(map(str,cuts)),flush=True)
print("parameter families (all integer m>=2, each k) by common-cut success",dict(stats))
```
