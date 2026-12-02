```python
from fractions import Fraction as Q
from math import factorial, prod, lcm
from collections import Counter

target = Q(89, 325)
Ly = 2**8 * 3**7 * 5**6 * 7 * 11 * 31 * 37 * 67
# For P of order 11, N_Ly(P) is transitive on involutions centralizing P:
# the involutions are conjugate and all Sylow 11-subgroups of 2.A11 are conjugate.
# Thus |N_Ly(P)|=110*f where f is the number of these involutions.
residue = (Ly // 110) % 11
fmin = next(f for f in range(1, 23, 2) if f % 11 == residue)
ly_lb = Q(2080970860,8473867399) + Q(1,11)*(1-Q(1,fmin))
print("Ly Sylow residue, minimum f, improved lower bound, excess:",
      residue, fmin, ly_lb, ly_lb-target)

def partitions(n, lo=1):
    if n == 0:
        yield ()
    for k in range(lo, n+1):
        for rest in partitions(n-k,k):
            yield (k,) + rest

def parity(a):
    return a.bit_count() & 1

# Construct the two 8-dimensional half-spin modules for A9 over F2.
# The vector module W consists of even subsets of 9, q(x)=wt(x)/2 mod 2.
W = [x for x in range(512) if not parity(x)]
pairs = []
U = W
while len(U)>1:
    a = next(x for x in U if x and x.bit_count()%4 == 0)
    b = next(x for x in U if x.bit_count()%4 == 0 and parity(a & x))
    pairs.append((a,b))
    U = [x for x in U if not parity(x&a) and not parity(x&b)]
assert len(pairs)==4

def cliff(x,s):
    out=0
    for j,(a,b) in enumerate(pairs):
        for i in range(16):
            if (s>>i)&1:
                if not ((i>>j)&1) and parity(x&b):
                    out ^= 1<<(i^(1<<j))
                if ((i>>j)&1) and parity(x&a):
                    out ^= 1<<(i^(1<<j))
    return out

def linear_table(cols):
    r=[0]
    for v in cols:
        r += [x^v for x in r]
    return r

def spin(lam):
    words=[]
    offset=0
    for k in lam:
        words.extend((1<<offset)|(1<<(offset+j)) for j in range(1,k))
        offset+=k
    basis=[i for i in range(16) if not parity(i)]
    cols=[]
    for i in basis:
        s=1<<i
        for x in words:
            s=cliff(x,s)
        assert not any((s>>j)&1 for j in range(16) if parity(j))
        cols.append(sum(((s>>j)&1)<<k for k,j in enumerate(basis)))
    return linear_table(cols)

# On either half-spin module complementary subsets in the exterior-algebra
# basis pair. The extraspecial extension has multiplication (v,a)(w,b)
# = (v+w,a+b+c(v,w)), q(v)=c(v,v).
reverse=[int(f"{v:08b}"[::-1],2) for v in range(256)]
def c(v,w):
    return parity(reverse[v & 240] & w)
def q(v):
    return c(v,v)
def mul(a,b):
    return (a^b) ^ (c(a&255,b&255)<<8)

def bound(lam, M):
    m=lcm(*lam)
    assert all(q(v)==q(M[v]) for v in range(256))
    K=[v for v in range(256) if M[v]==v]
    s=sum(q(v)==0 for v in K)
    if m%2:
        # Over an odd permutation, conjugate its odd lift by E. Each conjugate
        # centralizes a group of order 2|K| in E, containing 2s-1 involutions.
        even=Q(1+2*(len(K)-s),2*len(K))
        oddfix=Q(1,2*len(K)*(2*s-1))
        return even,oddfix
    # Lift the isometry M to an automorphism A of E by lifting its basis
    # images. For a lift h inducing A, h^m=e0 is determined up to z by
    # A^m=Inn(e0). Check BOTH signs for a rigorous upper bound.
    A=[0]
    for i in range(8):
        A += [mul(x,M[1<<i]) for x in A]
    A += [v^256 for v in A]
    am=list(range(512))
    for _ in range(m):
        am=[A[x] for x in am]
    candidates=[v for v in range(256) if all(
        am[1<<i]==((1<<i) ^ (((reverse[v]>>i)&1)<<8)) for i in range(8))]
    assert len(candidates)==1
    e0=candidates[0]
    counts=[0,0]
    for e in range(256):
        x=e
        norm=0
        for _ in range(m):
            norm=mul(norm,x)
            x=A[x]
        p=mul(norm,e0)
        for sign in (0,1):
            v=p^(sign<<8)
            counts[sign]+=int(v==256 or q(v&255))
    return Q(max(counts),256),Q(0)

ev=of=tot=Q(0)
for lam in partitions(9):
    if (9-len(lam))%2:
        continue
    w=Q(2,prod(k**v*factorial(v) for k,v in Counter(lam).items()))
    tot+=w
    e,o=bound(lam,spin(lam))
    ev+=w*e
    of+=w*o
    print("Th spin A9 cycle type",lam,"weight",w,"even-at-z upper",e,
          "odd-fixer weighted-incidence upper",o)
assert tot==1
print("Th spin-model even mass at most",ev,"odd fixer mass at most",of,
      "delta at least",1-ev-of,"excess",1-ev-of-target)
```
