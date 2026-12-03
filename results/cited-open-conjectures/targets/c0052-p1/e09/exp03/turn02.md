```python
# Test the full p-factorization for the same 18 words. This distinguishes
# genuine [0,1] moments from merely passing the tests through order five.
from collections import Counter, defaultdict
from math import comb, gcd

def insert(F, r):
    out = defaultdict(int)
    for v, n in F.items():
        a, b, c = v
        if r == 1:
            if a: out[a-1,b+1,c+1] += n*a
            if b: out[a+1,b-1,c+1] += n*b
            if c: out[a+1,b+1,c-1] += n*c
            continue
        assert r == 3
        q = a+b+c
        base = (a+1,b+1,c+1)
        # For a single old factor x, the u, u^2, u^3 terms of U are
        # yz, x(y^2+z^2), yz(3x^2+y^2+z^2); the other factors are cyclic.
        # Collect the allocations 3, 2+1, 1+1+1 among distinct old vertices.
        out[base] += n*(a*b*c + 2*(a*b+b*c+c*a) + 3*q)
        for l, s in enumerate(v):
            if s >= 3:
                dest = [a+3,b+3,c+3]
                dest[l] -= 6
                out[tuple(dest)] += n*comb(s,3)
            if s:
                for j in range(3):
                    if j == l: continue
                    dest = list(base)
                    dest[l] -= 2
                    dest[j] += 2
                    out[tuple(dest)] += n*(s*(q-v[j]) + comb(s,2)*v[3-l-j])
    return out

def slices(word):
    F = {(1,0,0):1}
    q = total = 1
    for r in word:
        F = insert(F,r)
        total *= q*comb(q+2*r,r)//(q+2*r)
        q += r
        assert sum(F.values()) == total
    m = (q-1)//2
    rows = [[0]*(m-i+1) for i in range(m+1)]
    for (a,b,c),n in F.items():
        assert a%2 == 1 and b%2 == c%2 == 0 and a+b+c == q
        rows[a//2][b//2] += n
    assert rows[-1] == [0]
    return rows[:-1]

def gamma(row):
    d = len(row)-1
    g = []
    for k in range(d//2+1):
        g.append(row[k]-sum(c*comb(d-2*j,k-j) for j,c in enumerate(g)))
    assert min(g) >= 0 and row == row[::-1] and any(g)
    return g

def negative_root_certificate(g):
    # g has had its zero root removed. Each sign change on this rational
    # grid isolates a distinct negative root if the count exhausts the degree.
    k = len(g)-1
    if not k: return "constant", 0
    desc = g[-2::-1]
    logs = [x.bit_length()-y.bit_length() for x,y in zip(g,g[1:]) if x and y]
    for bits in (0,2):
        if not logs: break
        B = 1 << bits
        prev, changes = 1, 0
        for ell in range(min(logs)-1,max(logs)+2):
            e = ell-bits
            for n in range(B,2*B):
                z = g[-1]
                if e >= 0:
                    w = n << e
                    for c in desc: z = c-w*z
                else:
                    for j,c in enumerate(desc,1): z = (c << (-e*j))-n*z
                if z:
                    sg = 1 if z>0 else -1
                    changes += sg != prev
                    prev = sg
        changes += prev != (-1)**k
        if changes == k: return "sign brackets", 0

    from sympy import Poly, symbols
    t = symbols("t")
    G = Poly.from_list(g[::-1],gens=t,domain="ZZ")
    intervals = G.intervals(fast=True)
    # No nonnegative real root is possible since g >= 0 and g[0] > 0.
    if sum(mult for _,mult in intervals) == k:
        return "rational isolation", sum(mult-1 for _,mult in intervals)
    return "failure", G

def sturm_variations(f):
    seq = [f,f.diff()]
    while seq[-1].degree() > 0:
        a,b = seq[-2:]
        rem = -a.prem(b if b.LC()>0 else -b)
        assert not rem.is_zero
        seq.append(rem.primitive()[1])
    def variations(vals):
        signs = [1 if x>0 else -1 for x in vals if x]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    return (variations([s.LC()*(-1)**s.degree() for s in seq]),
            variations([s.TC() for s in seq]))

for scale in (1,2):
    L,K = 24*scale,16*scale
    N = L+3*K
    totals = defaultdict(Counter)
    for a in (3*scale,12*scale,21*scale):
        for b in (2*scale,8*scale,14*scale):
            word = (1,)*a+(3,)*b+(1,)*(L-a)+(3,)*(K-b)
            for i,row in enumerate(slices(word)):
                d = len(row)-1
                g = gamma(row)
                lo = next(j for j,c in enumerate(g) if c)
                hi = max(j for j,c in enumerate(g) if c)
                content = gcd(*g)
                part = [c//content for c in g[lo:hi+1]]
                method, extra = negative_root_certificate(part)
                if method == "failure":
                    print("CANDIDATE N,a,b,i:", (N,a,b,i))
                    print("Slice coefficients, ascending:",row)
                    neg = 0
                    for f,mult in extra.sqf_list()[1]:
                        left,right = sturm_variations(f)
                        print("Gamma factor degree, multiplicity, V(-inf), V(0):",
                              f.degree(),mult,left,right)
                        neg += mult*(left-right)
                    real = lo+(d-2*hi)+2*neg
                    print("Slice degree, real with multiplicity, nonreal:",
                          d-lo,real,d-lo-real)
                    raise SystemExit
                # A gamma root xi<0 gives p=1/(1-4*xi). A gamma zero at 0
                # gives p=1; padding to floor(d/2) gives p=0.
                t = totals["interior" if i else "i=0"]
                t["slices"] += 1
                t[method] += 1
                t["0<p<1"] += hi-lo
                t["p=0"] += d//2-hi
                t["p=1"] += lo
                t["excess interior p multiplicity"] += extra
                t["slice roots at -1"] += d-2*hi
                t["slice roots at 0"] += lo
                t["slice roots counted with multiplicity"] += d-lo
    print("N =",N, {key:dict(c) for key,c in totals.items()}, flush=True)
print("All prescribed factorizations certified.")
```
