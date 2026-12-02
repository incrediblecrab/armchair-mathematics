```python
from math import comb, factorial
from time import monotonic
from sympy import Poly, Rational, Symbol, ZZ

# Certify a whole large-field tail for each rank, not just sampled fields.
# With s=1/q and h_r=H_r/q^binom(r,2), grouping Theorem 4.1 by the
# last rank jump gives h_r=1+sum_{j>=2} [r choose j]_s h_{r-j}(x+...+x^{j-1}).
R = 48
width = (factorial(R).bit_length()+7)//8
bits = 8*width
z = Symbol("z")
H, row = [[1]], [1]
start = monotonic()
tails = {}

def unpack(v):
    raw = v.to_bytes(max(1, (v.bit_length()+7)//8), "little")
    return [int.from_bytes(raw[i:i+width], "little") for i in range(0,len(raw),width)]

def dominates(c, shift):
    # |c[0]| > sum_{i>0} |c[i]|/Q^i, Q=2^shift, with strict integer comparison.
    a = 0
    for b in c[1:]:
        a = (a << shift) + abs(b)
    return a < (abs(c[0]) << (shift*(len(c)-1)))

for r in range(1,R+1):
    row = [1]+[row[j-1]+(row[j] << (bits*j)) for j in range(1,r)]+[1]
    delta = [0]*(r+1)
    for j in range(2,r+1):
        for k,b in enumerate(H[r-j]):
            v = row[j]*b
            delta[k+1] += v
            delta[k+j] -= v
    h, v = [], 0
    for k in range(r):
        v += delta[k]
        h.append(v + (k==0))
    assert h == h[::-1]
    H.append(h)
    if r < 17:
        continue

    # Packing at s=2^bits is exact: the recurrence has nonnegative
    # coefficients and h_r(1,1)=r!, strictly below the packing base.
    hx = [unpack(v) for v in h]
    assert sum(map(sum,hx)) == factorial(r)
    d, n = (r-1)//2, r-1
    gamma, G = [], []
    for k in range(d+1):
        a = hx[k][:]
        for j,b in enumerate(gamma):
            if len(a)<len(b):
                a.extend([0]*(len(b)-len(a)))
            m = comb(n-2*j,k-j)
            for i,v in enumerate(b):
                a[i] -= m*v
        while a and not a[-1]:
            a.pop()
        assert a[:k]==[0]*k and a[k]==comb(n-k,k) and min(a)>=0
        gamma.append(a)
        G.append(a[k:])  # h_r=(1+x)^n G(s,s*x/(1+x)^2)

    # Choose rational separators between the d roots of the limiting G(0,z).
    P = Poly.from_list([a[0] for a in reversed(G)],z,domain=ZZ)
    iv = P.intervals(eps=Rational(1,r**3))
    assert len(iv)==d and all(m==1 and b<0 for (a,b),m in iv)
    signs = [(-1)**d]
    polys = []
    for ((_,b),_), ((a,_),_) in zip(iv,iv[1:]):
        p, t = int(b.p+a.p), int(b.q+a.q)  # mediant in the root gap
        c = [0]*max(map(len,G))
        for j,gj in enumerate(G):
            w = p**j*t**(d-j)
            for i,v in enumerate(gj):
                c[i] += w*v
        assert c[0]
        signs.append(1 if c[0]>0 else -1)
        polys.append(c)
    signs.append(1)
    assert all(a==-b for a,b in zip(signs,signs[1:]))
    shift = 1
    while not all(dominates(c,shift) for c in polys):
        shift += 1
    tails[r] = 1<<shift
    # G's leading z coefficient is positive throughout s>=0, and G(s,0)=1.
    # Hence these fixed separators prove d distinct negative roots for q>=Q.
    print("r",r,"gamma degree",d,"certified every real q >=",tails[r],
          "seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>235:
        break
print("tail cutoffs by rank:",tails,flush=True)
```
