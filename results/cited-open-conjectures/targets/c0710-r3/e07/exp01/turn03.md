```python
from itertools import combinations
from collections import defaultdict, Counter
from fractions import Fraction as F
from math import gcd, lcm, isqrt, prod
from sympy import factorint, primerange

# Regenerate in memory: separate sandbox runs do not share files.
groups = defaultdict(list)
for j in range(1,57):
    for k,l in combinations((i for i in range(1,57) if i != j),2):
        if k+l == j:
            continue
        h = F(k*l,k+l-j)
        n = h.numerator*(h.numerator-j*h.denominator)
        if n > 0 and isqrt(n)**2 == n:
            groups[j,h,F(isqrt(n),h.denominator)].append((k,l))
seeds = set()
for (j,h,d),pairs in groups.items():
    for p,r in combinations(pairs,2):
        s = tuple(sorted((0,j,*p,*r)))
        assert len(set(s)) == 6
        if gcd(*s) == 1 and s <= tuple(s[-1]-i for i in reversed(s)):
            seeds.add((s,h,d))
assert len(seeds) == 114 and len({s for s,h,d in seeds}) == 113

def add(P,Q,B,C):
    if P is None: return Q
    if Q is None: return P
    x,y=P; w,v=Q
    if x == w:
        if y == -v: return None
        m=(3*x*x-2*(B+C)*x+B*C)/(2*y)
    else:
        m=(v-y)/(w-x)
    t=m*m+B+C-x-w
    return (t,m*(x-t)-y)

def mul(n,P,B,C):
    Q=None
    while n:
        if n&1: Q=add(Q,P,B,C)
        n//=2
        if n: P=add(P,P,B,C)
    return Q

primes = list(map(int,primerange(5,110)))
qr = {p:{i*i%p for i in range(1,p)} for p in primes}
torsion_bounds, orders = Counter(), Counter()
candidates, example_rows = [], []
example = (0,1,2,11,17,35)
for s,h,d in sorted(seeds):
    for e in (d,-d):
        # Choosing -d exchanges u and 1/u and gives the second quotient.
        rr=sorted({((i-h-e)/(i-h+e))**2 for i in s})
        A=prod(h-e-i for i in s)
        assert len(rr)==3 and A*prod(1-r for r in rr)==(2*e)**6
        b,c=(A*(r-rr[0]) for r in rr[1:])
        den=lcm(b.denominator,c.denominator)
        g=F(gcd(int(b*den),int(c*den)),den)
        sf=prod(int(p) for p,k in factorint(g.numerator*g.denominator).items() if k%2)
        v2=g/sf
        v=F(isqrt(v2.numerator),isqrt(v2.denominator))
        assert v*v==v2
        B,C=int(b/v2),int(c/v2)
        assert B*v2==b and C*v2==c
        # The infinity of the original sextic gives z=1 on both quotients.
        X=A*(1-rr[0])/v2
        Y=A*(2*e)**3/v**3
        P=(X,Y)
        assert Y and Y*Y==X*(X-B)*(X-C)
        T=0
        reductions=[]
        for p in primes:
            if B*C*(B-C)%p==0: continue
            count=1
            for x in range(p):
                k=x*(x-B)*(x-C)%p
                count+=1 if k==0 else 2 if k in qr[p] else 0
            new=gcd(T,count)
            if new!=T: reductions.append((p,count))
            T=new
            if T==4: break
        assert T>=4 and T%4==0
        order=0
        if T>4 and mul(T,P,B,C) is None:
            order=next(n for n in range(2,T+1) if T%n==0 and mul(n,P,B,C) is None)
        torsion_bounds[T]+=1
        orders[order]+=1
        row=(s,str(h),str(e),B,C,str(X),str(Y),T,order,reductions)
        if order: candidates.append(row)
        if s==example: example_rows.append(row)

print("Primitive shapes / pairings / quotients:",113,len(seeds),sum(orders.values()))
print("Torsion order bounds:",sorted(torsion_bounds.items()))
print("Order of z=1 point (0 = certified infinite):",sorted(orders.items()))
print("Not already ruled out for rank zero:",len(candidates),
      "quotients on",len({r[0] for r in candidates}),"shapes")
print("Fields: shape, h, signed d, B, C, X, Y, torsion bound, point order, (good p,#E(Fp))")
for row in candidates: print(row)
print("Specified example:")
for row in example_rows: print(row)
```
