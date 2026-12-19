```python
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb
import sympy as S

# Compare actual size-44 prefixes to the symmetric degree-22 obstruction
# at its failing intercept. Use the local derivatives that determine E_2,
# not a comparison of the total numbers of trees.
t = S.symbols("t")
A = (-264, 1, 248)  # 8 times (-33, 1/8, 31)
one = {(0,0,0): 1}

@cache
def triples(d):
    return tuple((i,j,d-i-j) for i in range(d+1) for j in range(d-i+1))

@cache
def column(m,e,r):
    a = tuple(2*k+p for k,p in zip(m,(1-e,e,e)))
    out = []
    for h in triples(r):
        b = tuple(v+r-2*k for v,k in zip(a,h))
        if min(b)<0:
            continue
        d = [comb(v+k,k) for v,k in zip(b,h)]
        o = [comb(v+k-1,k-1) if k else 0 for v,k in zip(b,h)]
        c = d[0]*d[1]*d[2]-sum(d[i]*o[(i+1)%3]*o[(i+2)%3] for i in range(3))-2*o[0]*o[1]*o[2]
        if c:
            out.append((tuple(v//2 for v in b),c))
    return out

@cache
def actual(word):
    if not word:
        return one
    prev,r = word[:-1],word[-1]
    Q = {}
    for m,c in actual(prev).items():
        for k,b in column(m,sum(prev)%2,r):
            Q[k] = Q.get(k,0)+b*c
    size = 0
    count = 1
    for v in word:
        size += v
        count *= comb(size+v,v)
    assert sum(Q.values())*(size+1)==count
    return Q

def mulform(P,w):
    Q = {}
    for m,c in P.items():
        for j,k in enumerate(w):
            if k:
                a = list(m)
                a[j] += 1
                a = tuple(a)
                Q[a] = Q.get(a,0)+k*c
    return Q

def jet(m):
    # Value at A, three partials in the unscaled coordinates, and L^2.
    v = A[0]**m[0]*A[1]**m[1]*A[2]**m[2]
    first = tuple(8*(v*k//a) for k,a in zip(m,A))
    second = 0
    for i,j in product(range(3),repeat=2):
        k = m[i]*(m[j]-(i==j))
        if k:
            second += 64*v*k//(A[i]*A[j])
    return (v,*first,second)

def contract(P,table):
    return tuple(sum(c*table[k][i] for k,c in P.items()) for i in range(len(next(iter(table.values())))))

def pull(table,N,r):
    out = {}
    for m in triples(N//2):
        rows = [(c,table[k]) for k,c in column(m,N%2,r)]
        out[m] = tuple(sum(c*z[i] for c,z in rows) for i in range(len(next(iter(table.values())))))
    return out

target = one
ws = ((0,240,7),(1,0,1),(0,7,240),(1,1,0))
ms = (6,5,6,5)
for w,n in zip(ws,ms):
    for _ in range(n):
        target = mulform(target,w)
J = {k:jet(k) for k in triples(22)}
T = contract(target,J)
tau = tuple(F(z,T[0]) for z in T[1:])
print("Target ratios (partial_X,partial_Y,partial_Z,L^2)/P at (-33,1/8,31):",tau,flush=True)

# Also screen the actual outputs with the necessary Laguerre inequality
# Q'^2-Q Q'' >= 0 on this line. Never treat its failure as a slice failure.
K = {}
for k in triples(23):
    q = jet(k)
    K[k] = (q[0],sum(q[1:4]),q[4])
K = pull(K,44,2)
base = {k:J[k]+K[k] for k in J}

def macro(a):
    return (a,11-a)
choices = range(1,11)
left = {(a,b):actual(macro(a)+macro(b)) for a,b in product(choices,repeat=2)}
ranked, lagbad = [],[]
zeros = 0
for d in choices:
    V = pull(pull(base,33+d,11-d),33,d)
    for c in choices:
        W = pull(pull(V,22+c,11-c),22,c)
        for (a,b),P in left.items():
            z = contract(P,W)
            code = (a,b,c,d)
            if z[6]**2 < z[5]*z[7]:
                lagbad.append(code)
            if not z[0]:
                zeros += 1
                continue
            score = sum((F(v,z[0])-u)**2 for v,u in zip(z[1:5],tau))
            ranked.append((score,code))
ranked.sort()
print("Actual prefixes, undefined ratios, negative output Laguerre tests at intercept:",
      10**4,zeros,len(lagbad),flush=True)

def line(P):
    x = [S.Poly(8*t+a,t,domain=S.ZZ) for a in A]
    return sum((c*x[0]**i*x[1]**j*x[2]**k for (i,j,k),c in P.items()),x[0]*0)

def sturm(f):
    records = []
    for h,m in f.sqf_list()[1]:
        chain = [h,h.diff().primitive()[1]]
        while chain[-1].degree()>0:
            b = chain[-1]
            rem = chain[-2].prem(b if b.LC()>0 else -b)
            assert rem
            chain.append(-rem.primitive()[1])
        def changes(at):
            vals = [p.LC()*(-1)**p.degree() if at==-1 else p.LC() if at==1 else p.nth(0)
                    for p in chain]
            signs = [v>0 for v in vals if v]
            return sum(a!=b for a,b in zip(signs,signs[1:]))
        records.append((h.degree(),m,changes(-1),changes(0),changes(1)))
    return records

def counts(records):
    return tuple(sum(m*(u-v) for _,m,*vs in records for u,v in [(vs[0],vs[j])]) for j in (1,2))

# Independent determinant check of the turn-6 differential-operator certificate.
Q = {}
for m,v in target.items():
    for k,b in column(m,0,2):
        Q[k] = Q.get(k,0)+b*v
h = line(Q)
for w,n in zip(ws,ms):
    l = S.Poly(sum(k*(8*t+a) for k,a in zip(w,A)),t,domain=S.ZZ)
    h = h.exquo(l**(n-2))
h = h.primitive()[1]
print("Determinant reconstruction: residual ascending, Sturm records (degree,m,V-,V0,V+)",
      h.all_coeffs()[::-1],sturm(h),flush=True)

selected = list(dict.fromkeys([code for _,code in ranked[:5]]+lagbad[:5]))
print("Nearest prefix codes with floor(10^6 * squared distance):",
      [(code,int(score*10**6)) for score,code in ranked[:5]],flush=True)
for code in selected:
    word = sum((macro(v) for v in code),())
    P,Q = actual(word),actual(word+(2,))
    print("code, diagonal real counts (degree 22 input, 23 output):",
          code,counts(sturm(line(P)))[1],counts(sturm(line(Q)))[1],flush=True)
    total = nonzero = 0
    for i in range(24):
        a = [Q.get((i,j,23-i-j),0) for j in range(24-i)]
        if not any(a):
            continue
        assert a==a[::-1] and a[0]>0
        rec = sturm(S.Poly.from_list(a[::-1],t,domain=S.ZZ))
        neg,real = counts(rec)
        if real<len(a)-1:
            print("ACTUAL SLICE FAILURE: ordered word, i, ascending coefficients, degree, "
                  "real count with multiplicity, square-free Sturm records",
                  word+(2,),i,a,len(a)-1,real,rec,flush=True)
            raise SystemExit
        assert neg==real and all(m==1 for _,m,_,_,_ in rec)
        nonzero += 1
        total += real
    print("ordered word, nonzero full slices, certified simple negative roots:",
          word+(2,),nonzero,total,flush=True)
```
