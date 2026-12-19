```python
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import comb, gcd
import mpmath as mp
import sympy as s

x, t = s.symbols("x t")
mp.mp.dps = mp.iv.dps = 215

def schur(f, num, den=1):
    p = [c*num**i*den**(len(f)-1-i) for i,c in enumerate(f)]
    while len(p)>1:
        a,b = p[-1],p[0]
        if a <= abs(b):
            return False
        p = [a*p[i]-b*p[-1-i] for i in range(1,len(p))]
        h = gcd(*p)
        p = [c//h for c in p]
    return True

def candidates():
    for d,a in product(range(1,4),(1,2)):
        B = [(a*comb(d,i)*5**i-1)//2**i for i in range(1,d+1)]
        for tail in product(*(range(-b,b+1) for b in B)):
            g = (a,)+tail
            if gcd(*g)!=1 or any(v**d*sum(c*(2*v)**(d-i) for i,c in enumerate(g))<=0
                                  for v in (-1,1)):
                continue
            f = [0]*(2*d+1)
            for i,c in enumerate(reversed(g)):
                for j in range(i+1):
                    f[d-i+2*j] += c*comb(i,j)
            if not schur(f,2):
                continue
            G = s.Poly.from_list(g,t,domain=s.ZZ)
            if G.count_roots(-s.oo,-2) or G.count_roots(2,s.oo):
                continue
            F = s.Poly.from_list(f[::-1],x,domain=s.ZZ)
            if F.is_irreducible and not (a==1 and F.is_cyclotomic):
                yield g,f,G,int(G.count_roots(-2,2))

def angles(g,G,u):
    result = []
    if u:
        for (a,b),e in G.intervals(inf=-2,sup=2,eps=s.Rational(1,10000)):
            assert e==1
            aa,bb = (mp.mpf(int(v.p))/int(v.q) for v in (a,b))
            z = aa if a==b else mp.findroot(lambda y: mp.polyval(g,y),(aa,bb))
            result.append(mp.acos(z/2)/(2*mp.pi))
    assert len(result)==u
    return sorted(result)

def denominator_bits(g,thetas,N):
    bits = []
    last = Q(0)
    for theta in thetas:
        n,d = Q(mp.nstr(theta,205)).as_integer_ratio()
        p0,p,q0,q = 0,1,1,0
        while q<=4*N:
            a,r = divmod(n,d)
            p0,p,q0,q = p,a*p+p0,q,a*q+q0
            n,d = d,r
        center, width = Q(p,q),Q(1,2*q*N)
        lo,hi = center-width,center+width
        assert gcd(p,q)==1 and last<lo<hi<Q(1,2)
        last = hi
        def sign(y):
            z = 2*mp.iv.cos(2*mp.iv.pi*mp.iv.mpf(y.numerator)/y.denominator)
            v = mp.iv.mpf(g[0])
            for c in g[1:]:
                v = v*z+c
            assert v>0 or v<0
            return 1 if v>0 else -1
        assert sign(lo)!=sign(hi)
        bits.append(q.bit_length())
    return bits

counts = Counter()
maxima = defaultdict(lambda: [0,0])
round_bits = Counter()
for g,f,G,u in candidates():
    D,a = len(f)-1,g[0]
    k = -1
    L = Q(2,3) if a==2 else Q(0)
    E = Q(0)
    if D!=2*u:
        assert D-2*u==4
        k = 0
        while schur(f,2**k+1,2**k):
            k += 1
        L += Q(2,2**k+1)
        E = Q(28*(k+1),10)
    assert L>=Q(1,1000) and E<100
    th = angles(g,G,u)
    # Baker-Wuestholz with two principal logarithms log(z), log(-1):
    # degree <=6, modified heights <10, B<=3b. The constant
    # 18*3!*2^3*(32*6)^4*log(24)*10^2 is <10^16.
    # Thus |log |1-z^b|| < 10^20 log(3b) for b>=1.
    # For j>=10^80, sqrt(j/30)*L exceeds E+6*10^20 log(3j).
    N = 10**80
    best = None
    for step in range(6):
        bits = denominator_bits(g,th,N)
        if bits:
            round_bits[step] = max(round_bits[step],max(bits))
        # ||b theta|| >= 1/(2q) for b<=N; both conjugates count.
        H = (E+Q(14,10)*sum(bits))/L
        best = H if best is None else min(best,H)
        newN = int(30*best**2)
        if newN>=N or not th:
            N = min(N,newN)
            break
        N = newN
    key = D,a,u,k
    counts[key] += 1
    maxima[key][0] = max(maxima[key][0],int(2*best))
    maxima[key][1] = max(maxima[key][1],N)

assert sum(counts.values())==1481
print("Maximum certified denominator bit length by refinement round:",sorted(round_bits.items()))
print("Rows: (degree, leading coefficient, unit pairs, off-circle k), count,"
      " inclusive ceiling for 2*phi(j)/2^omega(j), inclusive ceiling for j")
for key in sorted(counts):
    print(key,counts[key],*maxima[key])
```
