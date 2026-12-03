```python
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb, prod

# A jet records [y^k s^d], with t=2y and s marking total shift.
# Scaling t by 2 keeps the recurrence integral, including the half-weight.
keys = [(k, d) for k in range(5) for d in range(k + 1)]
ix = {v: i for i, v in enumerate(keys)}
pairs = [[(ix[a, b], ix[k-a, d-b])
          for a in range(k+1) for b in range(a+1)
          if 0 <= d-b <= k-a] for k, d in keys]
one = (1,) + (0,) * 14

def mul(a, b):
    return tuple(sum(a[i]*b[j] for i, j in terms) for terms in pairs)

def jet(terms):
    v = [0]*15
    for k, d, x in terms:
        v[ix[k, d]] += x
    return tuple(v)

def add(a, b):
    return tuple(x+y for x, y in zip(a, b))

def sub(a, b):
    return tuple(x-y for x, y in zip(a, b))

# G^(N) is expanded in exp((N+p*d)x), p=1-2y.
# Keep the +1 and +2 jumps here; insert the single +3 jump by residue.
# A1=2y-8y^3-8y^4, A2=8y^3+16y^4.
step = jet([(0,0,1), (1,1,2), (3,1,-8), (4,1,-8),
            (3,2,8), (4,2,16)])

def differentiate(a, N):
    return tuple((N+d)*a[ix[k,d]]
                 - (2*d*a[ix[k-1,d]] if k>d else 0)
                 for k,d in keys)

cols = [None, one]
for n in range(1, 129):
    cols.append(mul(differentiate(cols[n], n), step))

@cache
def entry(i, n):
    if i == 0:
        return cols[n]
    return differentiate(entry(i-1, n), n)

@cache
def grouped_det(N):
    if not N:
        return one
    i = len(N)-1
    v = (0,)*15
    for j,n in enumerate(N):
        term = mul(entry(i,n), grouped_det(N[:j]+N[j+1:]))
        v = sub(v,term) if (i+j)%2 else add(v,term)
    return v

@cache
def f(n):
    v = [1,0,0,0,0]
    for h in range(1,n+1):
        a = n+1-h
        v = [a*v[k] + (h*v[k-1] if k else 0) for k in range(5)]
    return tuple(v)

@cache
def direct(N):
    if not N:
        return (1,0,0,0,0)
    r = len(N)
    v = [0]*5
    for j,n in enumerate(N):
        a, b = f(n+r-2), direct(N[:j]+N[j+1:])
        sign = (-1)**(r-1+j)
        for k in range(5):
            v[k] += sign*sum(a[h]*b[k-h] for h in range(k+1))
    return tuple(v)

@cache
def H(n):
    return sum((F(1,i) for i in range(1,n+1)), F(0))

def inspect(N):
    r, M = len(N), N[-1]
    B = comb(r,2)
    raw = grouped_det(N)
    W0 = raw[ix[0,0]]
    # Multiply by (1+t)^B and undo t=2y.
    g = [sum(F(comb(B,4-k)*raw[ix[k,d]], 2**k)
             for k in range(d,5) if 4-k <= B) for d in range(5)]

    # [z^-1] uses only the first four terms of Q(z+3)/Q(z) at infinity.
    q = [1,0,0,0,0]
    for n in N:
        q = [q[k]+sum(3*n**(h-1)*q[k-h] for h in range(1,k+1))
             for k in range(5)]
    jump3 = -F(q[4]+3*q[3]-4*q[2],72)
    # Independent check against the signed, unsorted Vandermonde shifts.
    shifts = -sum(F(n*(n-1)*(n+4),24) *
                  prod(F(n+3-m,n-m) for m in N if m!=n) for n in N)
    assert jump3 == shifts, (N,jump3,shifts)
    g[3] += W0*jump3
    c4 = direct(N)[4]
    assert sum(g) == c4 and W0 == direct(N)[0], (N,g,c4)
    W3 = F(raw[ix[3,3]],8)
    Q3 = max(0, F(M+3,4)*(H(M+3)-H(7)))
    assert g[4] >= Q3*W3, (N,g[4],Q3,W3)
    lower = sum(g[:4]) + Q3*W3
    return c4,g,lower,W0,jump3

families = {N for r in range(2,8) for N in combinations(range(1,13),r)}
for M in (16,20,24,32,48,64,96,128):
    for r in range(2,8):
        families.update((tuple(range(M-r+1,M+1)),
                         tuple(range(1,r))+(M,),
                         tuple(1+(M-1)*i//(r-1) for i in range(r)),
                         tuple(range(1,r//2+1))+tuple(range(M-r+r//2+1,M+1))))
families = sorted(N for N in families if comb(len(N),2)+sum(N)-len(N)>=8)
stats, examples = {}, {}
for N in families:
    r = len(N)
    c,g,L,w,j3 = inspect(N)
    if c <= 0:
        print("NONPOSITIVE FULL QUARTIC: I=",tuple(range(r)),
              "J=",tuple(n-1 for n in N),"D=",comb(r,2)+sum(N)-r,
              "[t^4]=",c,flush=True)
    s = stats.setdefault(r,dict(count=0,neg=0,zero=0,fail=0,failM=set(),
                                least=None,worst=None,negative_groups=[0]*5))
    s["count"]+=1
    s["neg"]+=c<0
    s["zero"]+=c==0
    if L<=0:
        s["fail"]+=1
        s["failM"].add(N[-1])
    s["least"]=min(s["least"] or (c,N),(c,N))
    if c>0:
        s["worst"]=min(s["worst"] or (L/c,N),(L/c,N))
    for d in range(5):
        s["negative_groups"][d]+=g[d]<0
    if N in ((3,5),(4,5),(1,3,4),(1,2,3,4),(1,2,3,4,5),(2,3,4,5)):
        examples[N]=(c,tuple(g),L,j3)

for r,s in stats.items():
    print("r",r,"checked",s["count"],"full negative/zero",s["neg"],s["zero"],
          "least (c4,N)",s["least"],"growth-bound failures",s["fail"],
          "sampled failing M",sorted(s["failM"]),
          "negative groups d=0..4",s["negative_groups"],
          "worst L/c4 at N",s["worst"])
for N,v in examples.items():
    print("N",N,"(full c4, groups d=0..4, growth lower bound, +3 term/W0)",v)
```
