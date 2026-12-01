```python
from math import comb
from fractions import Fraction
import sympy as sp

K = 12
ks = range(2, K+1)
rank = {1:1, 2:2, 3:2, 5:2, 8:3}
sub = {1:{1:1}, **{z:{1:z,z:1} for z in (2,3,5)},
       8:{1:8,2:12,3:2,5:1,8:1}}
U = [[(-1)**a * comb(n-a,a) for a in range(n//2+1)] for n in range(K+4)]

def addprod(dst, f, u, w):
    for i,a in enumerate(f):
        for j,b in enumerate(u):
            dst[i+j] += w*a*b

def scaled(q):
    B = [[0]*(K+1) for _ in range(K+1)]
    B[0][0] = 1
    for d in range(1,K+1):
        for c in range(d+1):
            B[d][c] = q**c*B[d-1][c] + (B[d-1][c-1] if c else 0)
    pure = [[1]]
    for n in range(1,K+1):
        f = [0]*(1+n//2)
        for c in range(n):
            addprod(f,pure[c],U[n-c],(-1)**(n-c+1)*B[n][c])
        pure.append(f)

    aug, base = {}, {}
    for d in range(K+1):
        for T in (1,2,3,5,8):
            n = d+rank[T]
            f = [a*(-1)**(n+1) for a in U[n]]
            p = [a*(-1)**(n+1) for a in U[n-1]]
            for S,m in sub[T].items():
                for c in range(d+1):
                    gap = n-c-rank[S]
                    if gap:
                        w = (-1)**(gap+1)*m*B[d][c]*q**((d-c)*rank[S])
                        addprod(f,aug[S,c],U[gap],w)
                        if T==8:
                            addprod(p,aug[S,c],U[gap-1],w)
            aug[T,d] = f
            if T==8:
                base[d] = p

    out = {}
    for k in ks:
        for h in range(k+1):
            g = [0]*(1+(k+2)//2)
            for c in range(h+1):
                addprod(g,pure[c],base[k-c],B[h][c])
            out[k,h] = tuple(a*q**j for j,a in enumerate(g))
    return out

# Each unscaled coefficient has q-degree <= binom(r,2). In the mixed
# recursion at h=0, a rank-l child contributes a multiplicity of degree
# (d-c)*l <= (r-l)*l. For the last pure c-space, the Gaussian factor
# has degree c*(h-c) <= c*(r-c), in addition to the two child bounds.
def bound(k):
    return comb(k+3,2) + (k+2)//2

Q = [scaled(q) for q in range(5,6+bound(K))]
checkq = 1009
check = scaled(checkq)
assert Q[0][2,0] == (1005888,5*2113428,25*287296)

def differences(vals):
    out = []
    while vals:
        out.append(vals[0])
        vals = [b-a for a,b in zip(vals,vals[1:])]
    return out

N = {}
for (k,h), row in Q[0].items():
    cols = [differences([v[k,h][j] for v in Q[:bound(k)+1]])
            for j in range(len(row))]
    assert all(sum(a*comb(checkq-5,i) for i,a in enumerate(col)) == b
               for b,col in zip(check[k,h],cols))
    rows = list(zip(*cols))
    assert rows[0][0]>0 and rows[0][-1]>0
    assert min(min(v[0],v[-1]) for v in rows)>=0
    N[k,h] = [v for v in rows if any(v)]
print("exact Newton rows",sum(map(len,N.values())),
      "max order",max(len(rows)-1 for rows in N.values()),
      "all endpoint coefficients certified",flush=True)

t = sp.Symbol("t")
def root_bounds(row):
    p = sp.Poly.from_list(row[::-1],t,domain=sp.ZZ).primitive()[1]
    roots = p.intervals(eps=sp.Rational(1,10**9))
    assert len(roots)==len(row)-1 and all(m==1 for ab,m in roots)
    def frac(x):
        return Fraction(int(x.p),int(x.q))
    return [(frac(a),frac(b)) for (a,b),m in roots]

roots = {(q,k,h):root_bounds(data[k,h]) for q,data in [(5,Q[0]),(checkq,check)]
         for k in ks for h in (0,k)}

known = {
    2:["-1/2"], 3:["-1","-1/4"], 4:["-1","-1/3","-1/6"],
    5:["-2","-1/2","-1/4","-1/6"],
    6:["-2","-1","-1/3","-2/9","-1/7"],
    7:["-3","-1","-1/2","-1/3","-3/14","-1/7"]
}

def test_group(group):
    m = (group[0]+2)//2
    extrema = [roots[q,k,h] for k in group for h in (0,k) for q in (5,checkq)]
    newton = [row for k in group for h in range(k+1) for row in N[k,h]]
    # Highest-order coefficients are quick tests of the limit at infinity.
    screen = [N[k,h][-1] for k in group for h in (0,k)]
    cuts, stats = [], []
    for j in range(m-1):
        lo = max(r[j][1] for r in extrema)
        hi = min(r[j+1][0] for r in extrema)
        if lo>=hi:
            return None
        def candidates():
            yield Fraction(known[m][j])
            for d in range(1,101):
                for a in range(int(lo*d//1)+1, -int((-hi*d)//1)):
                    if Fraction(a,d).denominator==d:
                        yield Fraction(a,d)
        sgn = (-1)**(m-1-j)
        for v in candidates():
            if not lo<v<hi:
                continue
            a,b = v.as_integer_ratio()
            weights = [sgn*a**z*b**(m-z) for z in range(m+1)]
            def val(row):
                return sum(x*y for x,y in zip(row,weights))
            if any(val(row)<0 for row in screen):
                continue
            vals = [val(row) for row in newton]
            if min(vals)>=0 and all(val(N[k,h][0])>0 for k in group for h in range(k+1)):
                cuts.append(v)
                stats.append((min(vals),vals.count(0)))
                break
        else:
            return None
    assert all(a<b for a,b in zip(cuts,cuts[1:]))
    return [str(v) for v in cuts],stats

for m in range(2,8):
    group = [k for k in ks if (k+2)//2==m]
    cert = test_group(group)
    if cert is not None:
        print("all q >= 5, k",group,"t/q cuts",cert[0],
              "(min signed numerator among nonzero rows, zeros) per cut",cert[1],flush=True)
    else:
        for k in group:
            print("single k",k,"certificate",test_group([k]),flush=True)
```
