```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, gcd
from time import monotonic
from sympy import factorint, isprime, prevprime

# Use the extension requirement itself. Let the second m-window have
# center h+1 and normalize its center sign to -1. Deficit >=4 implies
# all three m-windows at shifts 0,1,2 vanish, for BOTH n=m+2 and m+3.
# By Pascal their 1,2,1 combination is the centered (m+2)-window.
# Its old reflected pair sums are unchanged; there is one new endpoint
# pair with half-sum eta in {-1,0,1}. Prove eta=0 before using Lucas.
H0 = 40_000_000
start = monotonic()
a = H0
cover = 0
while a < 2**60:
    q = int(prevprime(2*a+1))
    b = min(2**60-1, (1000*q-1)//1991)
    assert a <= b and 1991*b < 1000*q and q <= 2*a and isprime(q)
    a = b+1
    cover += 1
# Turn 9 excludes old j<=h/100, so every retained coefficient in the
# extended row, including its center, is divisible by q; C(2h+2,0)=1.
# For h>=2^60 strengthen the old offset bound to R<3h/5.
cost = F(0)
for u in (F(1,2**29), F(1,4096), F(1,16), F(3,5)):
    assert F(4,3)*u*u > cost + F(3,2**60)
    b = 0
    while 2**b < 3*(1+u)/u:
        b += 1
    cost += b*u
# Nagura's theorem gives x<q<6x/5 for x=floor(8h/5)+2>25.
# Thus h+1+R<q<2h+2, so the very same divisibility forces eta=0.
print("Endpoint cancellation certified; finite prime-cover intervals:",cover,flush=True)

# For h=p+t, H=t+1 and p>2H, the two full bisections give
#   2 sum s_r B_H(r) = 1,     sum s_r r^2 B_H(r) = 0   (mod p),
# B_H(r)=C(2H,H-r)/C(2H,H). Indeed B_t(r)=(1-r^2/H^2)B_H(r),
# including r=H. Only r<=H are visible in either row: the left-edge
# Lucas sites are absent. One visible site is impossible. By turn 10
# there are at most two for 200H^2<=h+1, and by turn 13 at most one
# lies in [1,32]. For r<s the two congruences determine BOTH residues:
# 2 sign_r (s^2-r^2) B_H(r)=s^2,  2 sign_s (s^2-r^2) B_H(s)=-r^2.
# The same prime must divide the two numerator errors, not either alone.

@lru_cache(maxsize=2048)
def local(t):
    b = [1]
    for i in range(t):
        b.append(b[-1]*(2*t-i)//(i+1))
    return b[::-1]

@lru_cache(maxsize=32768)
def bridge(h):
    # Independently reject an exceptional actual row by aligned Lucas
    # residues of up to six other primes. Never use an uncertified modulus.
    q, mod, target, v = h+1, 1, 0, []
    for used in range(1,7):
        q = int(prevprime(q))
        T = h-q
        if q >= 2**64 or 200*T > h or 200*T*T > h+1:
            return 0
        assert isprime(q)
        a = local(T)
        v.extend([0]*(T-len(v)))
        inv = pow(mod,-1,q)
        v = [x+mod*((y-x)*inv%q) for x,y in zip(v,a[1:])]
        target += mod*((a[0]*pow(2,-1,q)-target)*inv%q)
        mod *= q
        z = {0,*v,*((-x)%mod for x in v)}
        if not any((target-x)%mod in z for x in z):
            return used
    return 0

def test(t):
    H = t+1
    assert 200*H*H <= H0+1 and 200*H < H0
    C = local(H)
    ratios = [F(x,C[0]) for x in C]
    smooth = factorial(2*H)
    candidates, unresolved = set(), set()
    tested = 0
    for s in range(33,H+1):
        ss = s*s
        B,D = ratios[s].as_integer_ratio()
        for r in range(1,s):
            rr = r*r
            A,E = ratios[r].as_integer_ratio()
            f = 2*(ss-rr)
            for x in (f*A-ss*E,-f*A-ss*E):
                for y in (f*B+rr*D,-f*B+rr*D):
                    tested += 1
                    g = gcd(x,y)
                    assert g  # No integral two-site solution at H>=33.
                    if g <= H0-t:
                        continue
                    while g > H0-t:
                        d = gcd(g,smooth)
                        if d==1:
                            break
                        g //= d
                    if g <= H0-t:
                        continue
                    if g >= 2**64:
                        unresolved.add(("unfactored gcd",g))
                        continue
                    for p in factorint(g):
                        p = int(p)
                        assert isprime(p)
                        if p+t > H0:
                            candidates.add(p+t)
    counts = Counter(bridge(h) for h in candidates)
    unresolved.update(("bridge",h) for h in candidates if not bridge(h))
    return tested,candidates,counts,unresolved

total = Counter()
exceptions = set()
open_rows = []
closed = []
for t in range(1,446):
    if monotonic()-start > 225:
        break
    tested, rows, counts, unresolved = test(t)
    total["signed offset pairs"] += tested
    for k,v in counts.items():
        total[("exception bridges",k)] += v
    exceptions.update(rows)
    if unresolved:
        open_rows.append((t,len(unresolved),sorted(unresolved)[:2]))
    else:
        closed.append(t)
    if t%64==0:
        print("through shift",t,"unclosed shifts",len(open_rows),
              "seconds",round(monotonic()-start,1),flush=True)
print("Shifts tested: 1 through",t if t in closed or any(s[0]==t for s in open_rows) else t-1)
print("Counts:",dict(total),"distinct exceptional h:",len(exceptions),
      "largest:",max(exceptions,default=None))
print("Unclosed shifts:",open_rows[:40],"number",len(open_rows))
print("Closed shifts:",len(closed),"first",min(closed),"last",max(closed),
      "seconds",round(monotonic()-start,1))
```
