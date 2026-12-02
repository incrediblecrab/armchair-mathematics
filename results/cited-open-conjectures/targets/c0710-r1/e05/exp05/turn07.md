```python
from math import gcd, isqrt
from collections import Counter
from sympy import primerange
import numpy as np

# Extend the determinant test to arbitrary 13-root templates with g <= LIMIT,
# without a width cutoff or a modulus harvest. Use the turn-6 exclusion:
# a winning template has no triple of reduced root-gap width <= B.
B, LIMIT = 1536, 10**11
def wmax(g):
    return (isqrt(1 + 224*g) - 1)//2  # W(W+1) <= 56g

# For each p^a || g, offsets occupy two distinct classes, 0 and -u/v.
# Any product D of <=2 such factors has <=4 classes, so some triple is
# constant mod D. Consequently (B+1)D <= W. If two sign vectors differ
# on <=2 coordinates, g/D divides their gap, giving g <= W^2/(B+1),
# impossible. Disjoint radius-1 binary balls thus force >=7 prime factors.
assert all(13*(h+1) > 2**h for h in range(7))
paircap = wmax(LIMIT)//(B+1)
powers = []
for p in map(int, primerange(2, paircap//13+1)):
    t = p
    while t <= paircap//13:
        powers.append((t,p))
        t *= p
powers.sort()

# Pick the two largest prime powers, whose product L is <= paircap.
# The second largest is >=13 since the bases include seven distinct primes.
# A triple constant mod L has raw gap gcd h divisible by L and h<=W/(B+1).
# Any remaining p^a either divides h or divides e*w*(w-e), where the
# triple's normalized offsets are 0,e,w. Partial divisibility of h is
# impossible because the two residues have unit difference.
bounds = {}
Ls = set()
gstats = Counter()
least = None
def record(factors, g):
    global least
    L = factors[0]*factors[1]
    W = wmax(g)
    if W < (B+1)*L:
        return
    gstats[len(factors)] += 1
    least = g if least is None else min(least,g)
    Ls.add(L)
    for h in range(L,W//(B+1)+1,L):
        if any(1 < gcd(t,h) < t for t in factors):
            continue
        rest = tuple(sorted(t for t in factors if h%t))
        bounds[rest] = max(bounds.get(rest,0),W//h)

def visit(opts, start, factors, g):
    if len(factors)>=7:
        record(factors,g)
    for j in range(start,len(opts)):
        t = opts[j]
        if g*t > LIMIT:
            break
        if gcd(t,g)==1:
            visit(opts,j+1,factors+(t,),g*t)

for i,(P,p) in enumerate(powers):
    for Q,q in powers[:i]:
        if P*Q>paircap:
            break
        if Q>=13 and p!=q:
            opts = [t for t,r in powers if t<Q and r not in (p,q)]
            visit(opts,0,(P,Q),P*Q)
print("g limit, max W, max product of two largest prime powers:",
      LIMIT,wmax(LIMIT),paircap)
print("eligible g by number of prime factors:",sorted(gstats.items()),
      "least:",least,"distinct complementary factorizations:",len(bounds),
      "largest required anchor width:",max(bounds.values(),default=0),flush=True)

# gcd(e,w)=1 makes e,w-e,w pairwise coprime. Assign each complementary
# prime power to exactly one of these numbers. Enumerate multiples of the
# two largest assigned products; the third number must be their sum or
# absolute difference. Pooling upper bounds only enlarges the search.
shapes = set()
def gen(rest, i, groups, b):
    if i < len(rest):
        t = rest[i]
        for j in range(3):
            if (j and groups[j]==groups[j-1]) or groups[j]*t>b:
                continue
            z = list(groups)
            z[j] *= t
            gen(rest,i+1,tuple(sorted(z,reverse=True)),b)
        return
    X,Y,Z = groups
    for x in range(X,b+1,X):
        for y in range(Y,b+1,Y):
            if gcd(x,y)!=1:
                continue
            for z in (x+y,abs(x-y)):
                if not 0<z<=b or z%Z:
                    continue
                a,c,w = sorted((x,y,z))
                if w>B:
                    shapes.add((a,w))
                    shapes.add((c,w))

for rest,b in bounds.items():
    gen(rest[::-1],0,(1,1,1),b)
print("additional reduced (e,w) anchors:",len(shapes),flush=True)

# In primitive full roots, G_prim=4*v*g/gcd(u,2v)^2 is a multiple of g,
# and all roots are units mod G_prim. Dividing the three anchor roots by
# their gcd therefore preserves their congruence mod L. In the integral
# triple model U,U+2Ve,U+2Vw this implies L|2V. Also g divides the
# primitive triple square-difference gcd. Both are necessary filters only.
E = np.array([e for e,w in sorted(shapes)],dtype=np.int64)
W = np.array([w for e,w in sorted(shapes)],dtype=np.int64)
Vok = np.zeros(56*int(W.max(initial=0))+1,dtype=bool)
for L in Ls:
    Vok[::L//gcd(2,L)] = True
E2,W2 = E*E,W*W
primes = (11,13,17,19,23,29,31,37,41,43,47,53,59,61)
masks = {}
for p in primes:
    qr = {j*j%p for j in range(1,p)}
    for t in range(p):
        for chi in (True,False):
            masks[p,t,chi] = sum(1<<(j+56) for j in range(-56,57)
                                  if (t+j)%p==0 or (((t+j)%p in qr)==chi))
    masks[p,"qr"] = qr
st = Counter()
win = None
for s in range(2,57):
    for n in range(1,s):
        VV,UU = s*E-n*W,n*W2-s*E2
        ids = np.flatnonzero((VV>0)&(UU>0))
        st["positive_anchors"] += ids.size
        ids = ids[Vok[VV[ids]]]
        st["after_L"] += ids.size
        for i in ids:
            e,w,U,V = int(E[i]),int(W[i]),int(UU[i]),int(VV[i])
            D = 4*V*w*e*(w-e)
            d = gcd(U,2*V)
            G3,rem = divmod(D*gcd(s,n),d*d)
            assert rem == 0
            if G3 < least:
                continue
            st["after_triple_gcd_size"] += 1
            A = U*U
            bits = ((1<<(113-s))-1)<<s
            for p in primes:
                if D%p:
                    bits &= masks[p,A*pow(D,-1,p)%p,D%p in masks[p,"qr"]]
                    if bits.bit_count()<13:
                        break
            if bits.bit_count()<13:
                continue
            st["after_modular_sieve"] += 1
            js = []
            while bits:
                bit = bits & -bits
                bits -= bit
                j = bit.bit_length()-57
                val = A+j*D
                if val>=0 and isqrt(val)**2==val:
                    js.append(j)
            for start in range(s-56,1):
                ix = tuple(j-start for j in js if start<=j<=start+56)
                if len(ix)>=13:
                    base = A+start*D
                    exact = tuple(j for j in range(57) if base+j*D>=0
                                  and isqrt(base+j*D)**2==base+j*D)
                    assert exact==ix
                    if win is None:
                        win = (57,D,base,exact,(0,e,w),n,s)
print("anchor counts:",dict(st))
print("counterexample (N,q,a,indices,triple,n,s):",win)
```
