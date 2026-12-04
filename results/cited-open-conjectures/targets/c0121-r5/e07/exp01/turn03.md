```python
from functools import cache
from itertools import permutations
from math import comb
from fractions import Fraction

@cache
def B(n,k):
    return comb(n,k) if 0 <= k <= n else 0

# Check an all-powers certificate for the only non-binomial direction.
# H_ij(Z) = [A^i B^j](1+A+AB)^a(1+B+BZ)^b(1+Z+ZA)^c.
# Substitute B=V/(1+Z), then extract A:
# H_ij(Z) = (1+Z)^(c+j-i) [V^j S^(a+c-i)]
#           (1+V)^b (S+1+Z+V)^a (S+Z)^c.
# The polynomial inside extraction is real stable (a product of linear
# forms). Coefficient extraction preserves stability or gives zero;
# dividing out a power of 1+Z when c+j-i<0 cannot introduce a zero.
# Thus every nonzero H_ij has only real nonpositive zeros.

def K(a,b,c,i,j):
    # Polynomial after extracting S,V, before the (1+Z) shift.
    out = [0]*(i+1)
    for h in range(max(0,i-c),min(i,a)+1):
        for m in range(max(0,j-b),min(h,j)+1):
            t = B(a,h)*B(c,i-h)*B(h,m)*B(b,j-m)
            for s in range(h-m+1):
                out[i-h+s] += t*B(h-m,s)
    return out

@cache
def original(a,b,c):
    if a+b+c == 0:
        return {(0,0,0):1}
    if c:
        prev, moves = original(a,b,c-1), ((0,0,1),(1,0,1))
    elif b:
        prev, moves = original(a,b-1,c), ((0,1,0),(0,1,1))
    else:
        prev, moves = original(a-1,b,c), ((1,0,0),(1,1,0))
    p = prev.copy()
    for (i,j,k),v in prev.items():
        for I,J,L in moves:
            key = i+I,j+J,k+L
            p[key] = p.get(key,0)+v
    return p

def shift(p,n):
    out = [0]*(len(p)+n)
    for i,x in enumerate(p):
        for j in range(n+1):
            out[i+j] += x*B(n,j)
    while out and not out[-1]:
        out.pop()
    return out

rows = nonzero = divisions = 0
for a in range(1,11):
    for b in range(1,12-a):
        for c in range(1,13-a-b):
            H = original(a,b,c)
            for i in range(a+c+1):
                for j in range(a+b+1):
                    p = [H.get((i,j,k),0) for k in range(b+c+1)]
                    t = c+j-i
                    assert shift(p,max(-t,0)) == shift(K(a,b,c,i,j),max(t,0))
                    rows += 1
                    nonzero += any(p)
                    divisions += t<0 and any(p)
print("bounded formal polynomial comparisons, nonzero rows, nonzero divisions:",
      rows, nonzero, divisions)

# On the observed extremal slices H_{D+1,3D}(Z)=Z*(1+Z)^(2D).
# Reconstruct the entire Laurent row from the stable extraction certificate.
for D in (8,16,32):
    a,b,c = D,2*D,1
    i,j,k0 = D+1,3*D,D+1
    H = shift(K(a,b,c,i,j),c+j-i)
    assert H == [0]+[B(2*D,k) for k in range(2*D+1)]
    f = [v*B(i,D//2+k-k0)*B(j,3*D//2+k0-k) for k,v in enumerate(H)]
    L,C,R = f[k0+1],f[k0],f[k0-1]  # increasing Laurent exponent q=-k
    ratio = Fraction(L*R,C*C)
    assert ratio == Fraction(D,D+1)**2 * Fraction(D,D+4) * Fraction(3*D,3*D+2)**2
    print("D",D,"fixed",(3*D//2-1,-D//2,-2*D,-D-1,-3*D,2*D+1),
          "q",-k0,"LR/C^2",ratio)
```
