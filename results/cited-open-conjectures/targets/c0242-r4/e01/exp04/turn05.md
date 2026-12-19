```python
from math import comb, isqrt, prod
from fractions import Fraction
from time import monotonic
from sympy import nextprime
import numpy as np

# All parity patterns, all dimensions, bounded endpoint span g.
# Order the endpoints h-s, h-s-m, h-s-g, where N=2h, and put
# a,b,c = 4s^2,4(s+m)^2,4(s+g)^2. Write K=2N(N-1).
# The total signed weight W cannot vanish at a joint zero: otherwise
# the three weights annihilate 1,z,z^2, contradicting Vandermonde.
# Interpolating (z-a)(z-c) and (z-b)(z-c) in the two moment equations gives
# |wm/w0| = (c-a)/(c-b) * |K+(a-N)(c-N)| / |K+(b-N)(c-N)|.
# Since |wm|<|w0|, the triangle inequality gives
# |K+(a-N)(c-N)| < (c-b)|c-N|. This excludes N>=c, and implies
# K < (N-a+c-b)(c-N), i.e. 3N^2-(a+b+2)N+(a+b-c)c < 0.
# Also N^2 <= K < ((2c-a-b)/2)^2, so N<c-a and a<2(c-a).
# Thus s^2<2g(2s+g), hence s<4.5g, without any parity restriction.

def hbounds(a,b,c):
    T = a+b+2
    D = T*T-12*(a+b-c)*c
    if D <= 0:
        return 1,0
    v = isqrt(D-1)
    return (T-v+11)//12, (T+v)//12

def invfacts(p):
    f = [1]*p
    for i in range(1,p):
        f[i] = f[i-1]*i % p
    f[-1] = pow(f[-1],-1,p)
    for i in range(p-1,0,-1):
        f[i-1] = f[i]*i % p
    return np.array(f,dtype=np.int64)

def matches(s,low,G,p,inv):
    r = np.arange(G+1,dtype=np.int64)[None,:]
    z = 4*(s+r)**2
    for i0 in range(0,p,256):
        h = np.arange(i0,min(i0+256,p),dtype=np.int64)[:,None]
        A,B = (h-s)%p,(h+s)%p
        # The signed weight advances by -(h-s-r)/(h+s+r+1).
        # p>2s+2G+1, so numerator and denominator cannot both wrap.
        # After a numerator zero the weights vanish. After a denominator
        # zero, renormalize: all weights BEFORE that pole now vanish.
        post = B+r >= p
        w = inv[(A-r)%p]*inv[(B+r)%p] % p
        w[:,1::2] *= -1
        w[r>A] = 0
        x = (z-2*h)%p
        v = w*x % p
        u = w*(x*x-4*h*(2*h-1)) % p
        assert not np.any(post & (v==0) & (u==0))
        prefix = (2*h+post)*p*p
        # For a post-pole g, a pre-pole m cannot cancel its nonzero vector.
        src = (prefix+v*p+u)[:,2:G-1]
        perm = np.argsort(src,axis=1,kind="stable")
        vals = np.take_along_axis(src,perm,axis=1).ravel()
        perm = perm.ravel()
        before = ~post[:,low:]
        targets = (prefix[:,low:] + ((-v[:,low:]-before*v[:,:1])%p)*p
                   + (-u[:,low:]-before*u[:,:1])%p)
        ix = np.searchsorted(vals,targets)
        ok = vals[np.minimum(ix,len(vals)-1)] == targets
        for i,j in zip(*np.nonzero(ok)):
            g = low+int(j)
            k,key = int(ix[i,j]), targets[i,j]
            while k<len(vals) and vals[k]==key:
                m = 2+int(perm[k])
                if m<=g-2:
                    yield i0+int(i),m,g
                k += 1

# Cross-check the sieve, including both kinds of pole, against unreduced
# integer product polynomials at every residue for several small slices.
G = 8
p = int(nextprime(11*G+17))
inv = invfacts(p)
for s in (1,4,10,21,35):
    brute = set()
    for h in range(p):
        for g in range(4,G+1):
            for m in range(2,g-1):
                w = [(-1)**r * prod(h-s-i for i in range(r)) *
                     prod(h+s+i for i in range(r+1,g+1)) for r in (0,m,g)]
                x = [4*(s+r)**2-2*h for r in (0,m,g)]
                if (sum(i*j for i,j in zip(w,x))%p == 0 and
                    sum(i*(j*j-4*h*(2*h-1)) for i,j in zip(w,x))%p == 0):
                    brute.add((h,m,g))
    assert set(matches(s,4,G,p,inv)) == brute
print("Pole-aware two-moment sieve agrees with direct polynomials.",flush=True)

def exact(h,s,m,g):
    N = 2*h
    w = (comb(g,m)*comb(h+s+g,g),
         (-1)**m*comb(h-s,m)*comb(h+s+g,g-m),
         (-1)**g*comb(g,m)*comb(h-s,g))
    z = [4*(s+r)**2 for r in (0,m,g)]
    return (sum(i*(j-N) for i,j in zip(w,z)),
            sum(i*(j*j-3*(N-1)*j-N) for i,j in zip(w,z)))

def certificate(h,s,m,g):
    n = 2*h-1
    ds = tuple(h-s-r for r in (g,m,0))
    left = [k for d in ds for k in (d-1,d)]
    k0 = min(left)
    cert = [Fraction(0) for _ in range(5)]
    for k in left:
        v = (-1)**k*Fraction(comb(n-k0,k-k0),comb(k,k-k0))
        for j in range(5):
            cert[j] += v*(k**j-(n-k)**j)
    assert cert == [0]*5
    return n,ds,[int(v) for v in cert]

start = monotonic()
previous = 3
controls,hits = [],[]
for G in (48,96,144,192,240,288,336,384):
    low = previous+1
    p = int(nextprime(11*G+17))
    inv = invfacts(p)
    stats = [0,0,0,0]
    complete = True
    for s in range(1,(9*G+1)//2):
        if monotonic()-start > 247:
            print("Partial span band:",(low,G),"completed all s through",s-1,
                  "counts",stats,flush=True)
            complete = False
            break
        a,cmax = 4*s*s,4*(s+G)**2
        # Replacing b by a and c by cmax only enlarges the necessary interval:
        # both factors in (N-a+c-b)(c-N) are positive at a solution.
        L,U = hbounds(a,a,cmax)
        if max(L,s+low+1)>U:
            continue
        for i,m,g in matches(s,low,G,p,inv):
            stats[0] += 1
            L,U = hbounds(a,4*(s+m)**2,4*(s+g)**2)
            L = max(6,L,s+g+1)
            for h in range(L+(i-L)%p,U+1,p):
                stats[1] += 1
                A,B = exact(h,s,m,g)
                if A==0:
                    stats[2] += 1
                    if B==0:
                        stats[3] += 1
                        obj = certificate(h,s,m,g)
                        (controls if h==6 else hits).append(obj)
                        print("CONSTANT CONTROL" if h==6 else "COUNTEREXAMPLE",
                              obj,flush=True)
    if not complete:
        break
    print("ALL dimensions, all consecutive endpoint gaps >=2, span in",
          (low,G),": [residue triples, integer lifts, lifts with S1=0, joint zeros]",
          stats,flush=True)
    previous = G
assert controls == [(11,(1,3,5),[0]*5)]
print("Fully exhausted all dimensions for spans 4 through",previous,
      "; nonconstant hits:",hits)
```
