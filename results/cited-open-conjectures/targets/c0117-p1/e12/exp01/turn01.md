```python
from collections import defaultdict, Counter
from fractions import Fraction
from math import factorial

S = 42
P = [[1]]
prev = {(): 1}
shape_count = tied = component_count = norm_count = 0
fail = Counter()
first = {}
max_ratio = (Fraction(0), None)
min_gap = None

def check(label, ok, witness):
    if not ok:
        fail[label] += 1
        first.setdefault(label, witness)

def le_radical(x, rad):
    return x <= 0 or x*x <= 4*rad

for t in range(1, S+2):
    nxt = defaultdict(int)
    for lam, f in prev.items():
        for r, h in enumerate(lam):
            if r == 0 or lam[r-1] > h:
                nxt[lam[:r] + (h+1,) + lam[r+1:]] += f
        nxt[lam + (1,)] += f

    row = [0]*(t+1)
    lower_norm2 = [0]*(t+1)
    for lam, f in nxt.items():
        h, mu = lam[0], lam[1:]
        tie = bool(mu and mu[0] == h)
        top = 0 if tie else prev[((h-1,) + mu) if h > 1 else ()]
        lower = f - top
        shape_count += 1
        tied += tie
        check("top-corner fraction", t*top <= h*f, (lam, f, top))
        if h < t:
            component_count += 1
            check("component", (t-h)*top <= h*lower, (lam, top, lower))
        row[h] += f*f
        lower_norm2[h] += lower*lower
    assert sum(row) == factorial(t)
    P.append(row)
    s = t-1
    for i in range(1, s+1):
        j = s-i
        a, b, c = P[s][i], P[s][i-1], row[i]
        rad = (j+1)*a*b
        norm_count += 1
        check("projected up norm", lower_norm2[i] <= (j+1)*a, (s,i))
        check("width ratio", (j+1)*b <= i*i*a, (s,i,a,b))
        check("branching bound", le_radical(c-(j+1)*a-b, rad), (s,i,a,b,c))
        check("combined bound", c-b <= (s+i+1)*a, (s,i,a,b,c))
        ratio = Fraction((j+1)*b, i*i*a)
        gap = Fraction((s+i+1)*a-c+b, a)
        if ratio > max_ratio[0]:
            max_ratio = ratio, (s,i)
        if min_gap is None or gap < min_gap[0]:
            min_gap = gap, (s,i)
    prev = nxt

def p(t,i):
    return P[t][i] if 0 <= i <= t else 0

def D(m,n,d):
    return sum(p(m-1,i)*p(n+1,d-i)-p(m,i)*p(n,d-i) for i in range(m+1))

endpoint_pairs = boundary_negative = 0
for s in range(1,S+1):
    m = s+1
    for n in range(max(m,2*s-2), 2*s+5):
        for i in range(1,m+1):
            j = s-i
            a,b,c = p(s,i),p(s,i-1),p(m,i)
            for ell in range(max(1,j+2),n+1):
                u = n-ell+1
                left, right = n*a+b-c, ell*a+u*b-c
                w = (m,n,i+ell,i,ell,left,right)
                endpoint_pairs += 1
                if i == m:
                    check("i=m", (left,right) == (0,u-1), w)
                else:
                    check("left lower bound", left >= (n-s-i-1)*a, w)
                    x = (ell-j-1)*a+(n-ell)*b-right
                    check("right lower bound", le_radical(x,(j+1)*a*b), w)
                    if ell < n:
                        check("endpoint product",
                              (ell-j-1)*(n-ell) >= n-j-2, w)
                if n >= 2*s-1:
                    check("both endpoints at linear cutoff", min(left,right) >= 0, w)
                elif min(left,right) < 0:
                    boundary_negative += 1

print("shape checks, tied first rows, nonempty-tail component checks:",
      shape_count,tied,component_count)
print("width triples:",norm_count,"largest (j+1)b/(i^2 a):",max_ratio,
      "least normalized combined slack:",min_gap)
print("endpoint pairs:",endpoint_pairs,"negative pairs one below cutoff:",boundary_negative)
print("failed claimed bounds:",dict(fail),first)

m,n,d,i = 12,20,13,11
a,b,c = p(m-1,i),p(m-1,i-1),p(m,i)
print("just below cutoff (m,n,d,i,a,b,c,F(1),full D):",
      (m,n,d,i,a,b,c,n*a+b-c,D(m,n,d)))

m,n,d = 12,21,12
ends = []
for i in range(1,m):
    ell = d-i
    a,b,c = p(m-1,i),p(m-1,i-1),p(m,i)
    ends.append((n*a+b-c,ell*a+(n-ell+1)*b-c,i))
print("border degree d=m=12 at n=21: minimum left and right, with i:",
      min((l,i) for l,r,i in ends),min((r,i) for l,r,i in ends))
residual = [(D(12,n,d),n,d) for n in range(12,21) for d in range(12,12+n+1)]
print("m=12 residual n=12..20, d>=12: signs and least positive:",
      dict(Counter((z>0)-(z<0) for z,n,d in residual)),min(v for v in residual if v[0]>0))
```
