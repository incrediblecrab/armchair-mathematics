```python
from collections import Counter
from functools import cache
from itertools import permutations

mu = (3,)*4 + (2,)*3 + (1,)*3
v = (10, 7, 4)
n = sum(mu)
S = sum(i*r for i, r in enumerate(mu, 1))
A = sum(r*(r-1)//2 for r in mu)
parts = sorted((n-b-c, b, c) for b in range(n+1) for c in range(b+1)
               if n-b-c >= b)
def dominates(r, e):
    return r[0] >= e[0] and r[2] <= e[2]
targets = [r for r in parts if dominates(r, v)]
delta = (2, 1, 0)
alts = [(p, (-1)**sum(p[i] < p[j] for i in range(3) for j in range(i+1, 3)))
        for p in permutations(delta)]

@cache
def kostka(r, a):
    if min(a) < 0:
        return 0
    x, y, z = a
    # The intermediate two-letter shape is (u,x+y-u).
    return max(0, min(r[0], x+y-r[2]) - max(r[1], x+y-r[1], x, y) + 1)

def trim(f):
    while f and not f[-1]:
        f.pop()
    return f

def add_shift(out, f, shift, scalar):
    assert shift >= 0
    if len(out) < len(f)+shift:
        out.extend([0]*(len(f)+shift-len(out)))
    for i, a in enumerate(f, shift):
        out[i] += scalar*a

def exact_div(f, den):
    f = trim(f[:])
    m = max(den)
    quo = [0]*max(0, len(f)-m)
    for i in range(len(quo)-1, -1, -1):
        a, rem = divmod(f[i+m], den[m])
        assert rem == 0, ("nonintegral quotient", i, rem)
        quo[i] = a
        if a:
            for j, b in den.items():
                f[i+j] -= a*b
    assert not any(f), ("nonzero remainder", f)
    return trim(quo)

def sparse(c):
    return {d:a for d,a in c.items() if a}

def eig(e, h, offset):
    return Counter(offset+p-h*x for p,x in zip(delta,e))

def operator(r, e, h):
    # [s_e] q^(h*r_1) D s_r, at parameters (q^(-h), q).
    # Delta(x) times the ith term's rational prefactor is Delta(x_i -> q*x_i).
    out = Counter()
    for p, sign in alts:
        a = tuple(e[i]+delta[i]-p[i] for i in range(3))
        k = kostka(r, a)
        if k:
            for i in range(3):
                out[h*(r[0]-a[i])+p[i]] += sign*k
    return sparse(out)

def initial(h):
    # q^(h*S) c_mu/(q-1)^n = q^A prod_cells [h*(leg+1)-arm]_q.
    f = [0]*A + [1]
    for i, row in enumerate(mu):
        for j in range(row):
            leg = sum(w > j for w in mu[i+1:])
            m = h*(leg+1) - (row-1-j)
            assert m > 0
            g = []
            for shift in range(m):
                add_shift(g, f, shift, 1)
            f = g
    return f

def conjugate(r):
    return tuple(sum(x >= j for x in r) for j in range(1,r[0]+1))

print("n,S,A,partitions,dominating,exactly_three_columns:",
      n,S,A,len(parts),len(targets),sum(r[2]>0 for r in targets))
for h in (4,5):
    D = h*S + A - n
    F = {}
    for r in targets:
        offset = h*r[0]
        er = eig(r,h,offset)
        assert operator(r,r,h) == er
        if r == v:
            F[r] = initial(h)
            continue
        num = []
        for e, f in F.items():
            if dominates(r,e):
                for shift, a in operator(r,e,h).items():
                    add_shift(num, f, shift, a)
        den = eig(v,h,offset)
        den.subtract(er)
        F[r] = exact_div(num, sparse(den))
        assert len(F[r]) <= D+1
    print("h,degree_bound:",h,D)
    for label, rows in (("all",targets),("width=3",[r for r in targets if r[2]])):
        tally = Counter()
        for r in rows:
            f = F[r]
            if not f:
                tally["zero_polys"] += 1
                continue
            lo = next(i for i,a in enumerate(f) if a)
            hi = len(f)-1
            g = f[lo:]
            tally["nonzero_polys"] += 1
            tally["positive_entries"] += sum(a>0 for a in g)
            tally["negative_entries"] += sum(a<0 for a in g)
            tally["internal_zeros"] += g.count(0)
            tally["palindromic"] += (g == g[::-1])
            tally["both_endpoints_one"] += (g[0]==g[-1]==1)
            tally["support_matches_[b+2c,D-b-2c]"] += (lo == r[1]+2*r[2] and hi == D-lo)
            if any(a<0 for a in g):
                d = next(d for d,a in enumerate(f) if a<0)
                print("NEGATIVE mu,h,lambda,degree,coefficient:",mu,h,conjugate(r),d,f[d])
        print(label,dict(tally))
    r = (11,7,3)
    f = F[r]
    lo = next((i for i,a in enumerate(f) if a), None)
    print("named lambda, support, first 8, center degree/value, value at 1:",
          conjugate(r), (lo,len(f)-1), f[lo:lo+8] if lo is not None else [],
          (D//2, f[D//2] if D//2<len(f) else 0), sum(f))
```
