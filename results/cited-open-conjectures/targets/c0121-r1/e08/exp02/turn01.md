```python
from collections import defaultdict, Counter
from functools import cache
from fractions import Fraction
from math import comb

T = ((0,2),(2,4),(0,4),(0,5),(5,7),(7,9),(5,9))
target = ((1,9),(2,8),(3,7),(4,6))
zero = (0,)*7
one = {zero: 1}
unit = {e: tuple(int(i == j) for i in range(7)) for j,e in enumerate(T)}

def mul(P,Q):
    out = defaultdict(int)
    for x,s in P.items():
        for y,t in Q.items():
            out[tuple(i+j for i,j in zip(x,y))] += s*t
    return dict(out)

@cache
def p(i,j):
    if i > j: return p(j,i)
    if j-i in (1,9): return one
    if (i,j) in unit: return {unit[i,j]: 1}
    r,s = next((r,s) for r,s in T if i<r<j<s or r<i<s<j)
    out = Counter(mul(p(i,r),p(j,s)))
    out.update(mul(p(i,s),p(j,r)))
    return {tuple(a-b for a,b in zip(e,unit[r,s])): v for e,v in out.items()}

F = [p(*e) for e in target]

def B(n,j):
    return comb(n,j) if 0 <= j <= n else 0

# Direct coefficient extraction: choose W from shared, left-only,
# and right-only factors, then place the U and V marks separately.
@cache
def D(l,r,u,v,w,k):
    if not (0 <= k <= min(l,r)): return 0
    ans = 0
    for i in range(max(0,w-l-r+2*k), min(w,k)+1):
        for j in range(max(0,w-i-r+k), min(w-i,l-k)+1):
            s = w-i-j
            ans += (B(k,i)*B(l-k,j)*B(r-k,s)*
                    B(l-i-j,u)*B(r-i-s,v))
    return ans

# Independent avoidance count: N[f] counts configurations with f
# forbidden pairs in the full pairing, before imposing any avoidance.
def forbidden(l,r,u,v,w):
    if l > r: return forbidden(r,l,v,u,w)
    h = l+r-u-v
    N = [0]*(l+1)
    for j in range(max(0,u+v-r), min(u,v)+1):
        ways = B(l,u)*B(u,j)*B(r-u,v-j)
        m = l-j
        for f in range(max(0,w-h+m), min(m,w)+1):
            N[f] += ways*B(m,f)*B(h-m,w-f)
    return N

def avoidance_check(l,r,u,v,w):
    N = forbidden(l,r,u,v,w)
    t = min(l,r)
    vals = [D(l,r,u,v,w,k) for k in range(t+1)]
    for k,d in enumerate(vals):
        assert d*B(t,k) == sum(n*B(t-f,k) for f,n in enumerate(N))
    assert all(a*a >= b*c for b,a,c in zip(vals,vals[1:],vals[2:]))
    assert all(b >= a for b,a in zip(vals,vals[1:]))
    return len(vals)

comparisons = sum(avoidance_check(l,r,u,v,w)
                  for l in range(8) for r in range(8)
                  for u in range(l+1) for v in range(r+1)
                  for w in range(l+r-u-v+1))
print("D values compared independently with avoidance counts:", comparisons)

@cache
def heights(a,b,c,d,x,y):
    return tuple(sum(B(a,i)*B(c,x-i)*B(d,q-i)*B(b,y-q+i)
                     for i in range(max(0,x-c,q-d),min(a,x,q,b-y+q)+1))
                 for q in range(a+d+1))

def row(P,x,y,u,v,w):
    a,b,c,d = P
    l,r,k0 = a+b+c-x,b+c+d-y,b+c-x-y
    return [h*D(l,r,u,v,w,k0+q) if h else 0
            for q,h in enumerate(heights(*P,x,y))]

def ratio_checks(vals):
    pos = [i for i,v in enumerate(vals) if v]
    if not pos: return 0
    assert len(pos) == pos[-1]-pos[0]+1
    assert all(v*v >= u*w for u,v,w in zip(vals,vals[1:],vals[2:]))
    return max(0,len(pos)-2)

stats = Counter()
best = None
def check_direct(P,poly):
    global best
    a,b,c,d = P
    rows = defaultdict(dict)
    for (A,B_,C,z,Ap,Bp,Cp),coef in poly.items():
        assert A+B_+C-Ap-Bp-Cp == b+d-a-c
        u,v = B_+c,Bp+b
        x,y = b+c-A-u,b+c-Ap-v
        w = C+a+b+c-x
        assert Cp == -b-c-d+y+w
        q = z+sum(P)-u-v
        assert 0 <= q <= a+d and q not in rows[x,y,u,v,w]
        rows[x,y,u,v,w][q] = coef
    for key,actual in rows.items():
        vals = row(P,*key)
        assert vals == [actual.get(q,0) for q in range(a+d+1)], (P,key,actual,vals)
        stats["positive-neighbor triples"] += ratio_checks(vals)
        for q in range(1,len(vals)-1):
            L,C,R = vals[q-1:q+2]
            if L*R and (best is None or C*C*best[0].denominator < L*R*best[0].numerator):
                best = (Fraction(C*C,L*R),P,key,q,(L,C,R))
    stats["power tuples"] += 1
    stats["distinct full z rows"] += len(rows)
    stats["Laurent coefficients"] += len(poly)

def visit(P,poly,first=0):
    check_direct(P,poly)
    if sum(P) == 6: return
    for i in range(first,4):
        Q = list(P)
        Q[i] += 1
        visit(tuple(Q),mul(poly,F[i]),i)

visit((0,0,0,0),one)
print("All powers of total degree <= 6, Ptolemy vs formula:", dict(stats))
print("Minimum ratio in that screen (ratio,powers,counts,residual q,triple):", best)

P = (3,2,4,1)
poly = one
for f,n in zip(F,P):
    for _ in range(n): poly = mul(poly,f)
check_direct(P,poly)
x,y,u,v,w = 3,1,2,3,3
a,b,c,d = P
off = (b+c-x-u,u-c,-a-b-c+x+w,b+c-y-v,v-b,-b-c-d+y+w)
print("Mixed example: powers, fixed (02,24,04,57,79,59), first actual z exponent, row:",
      P,off,u+v-sum(P),row(P,x,y,u,v,w))

for P in [(137,3,61,17),(2,181,9,47),(19,67,211,4),(43,7,5,193)]:
    a,b,c,d = P
    x,y = (a+c)//2,(b+d)//2
    l,r = a+b+c-x,b+c+d-y
    u,v = l//3,r//2
    w = (l+r-u-v)//3
    avoidance_check(l,r,u,v,w)
    vals = row(P,x,y,u,v,w)
    n = ratio_checks(vals)
    ratio,q = min((Fraction(C*C,L*R),q)
                  for q,(L,C,R) in enumerate(zip(vals,vals[1:],vals[2:]),1) if L*R)
    print("Unequal powers, counts, triples, minimum ratio > 1, minimizing residual q:",
          P,(x,y,u,v,w),n,ratio>1,q)

m = 50
vals = row((2*m,0,2*m,0),2*m,0,0,0,0)
assert vals == [comb(2*m,q)**2 for q in range(2*m+1)]
print("m=50 exact near-equality ratio:",Fraction(vals[m]**2,vals[m-1]*vals[m+1]))
```
