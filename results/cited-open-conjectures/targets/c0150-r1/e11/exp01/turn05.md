```python
from fractions import Fraction
from functools import cache
import numpy as np
import sympy as sp

# Look for a limiting case of the same fused-edge switch: make the two
# rooted-color polynomials agree in every z-degree above 2, at any order
# a=3*2^j. Start with P3 rooted at its center versus an end. To double,
# join the two differently rooted copies and use the two ends of the new
# edge as the next two roots. The underlying free tree F_j is common.
#
# For the joined tree, B'_v - B'_w = B_v(S_F-B_w)-B_w(S_F-B_v)
#                              = S_F (B_v-B_w).
# Initially B_v-B_w = p_2*z-p_1*z^2. Thus in the five-block difference,
# the all-four-edges-forced term has degree exactly 4a+2, not 5a.
# Its leading coefficient, including the free hanging factor, is
# -p_1 * product_{i=0}^j S_(F_i). All other chain terms use blocks
# of order <=4a. Test this residue directly on the two full 6a-trees.

# S_F cannot vanish at exp(2*pi*i/r) for r>=4|F|. In a nonempty
# selected edge set the normalized magnitude gets an extra factor
# <= sin(pi/r)/sin(2*pi/r)=1/(2*cos(pi/r)) < 4/7 for |F|>=2.
# Only even numbers of selected edges can lower the real part.
t = Fraction(11, 7)  # pi/2 < t
loss = Fraction(4, 7)*t*t/(2*(1-t*t/12))
assert loss < 1
print("lower bound Re(S_F/p1^|F|) for r>=4|F|:", 1-loss)

@cache
def field(r, attempt):
    k = (10**6+r-1)//r
    while True:
        p = k*r+1
        if sp.isprime(p):
            if attempt == 0:
                g = int(sp.primitive_root(p))
                z = pow(g,k,p)
                assert pow(z,r,p)==1
                assert all(pow(z,r//h,p)!=1 for h in sp.factorint(r))
                return p,z
            attempt -= 1
        k += 1

def full_switch(j, r, p, zeta, hole):
    a = 3 << j
    n = 6*a
    assert r <= n < 2*r and (n+1)*(p-1)**2 < 2**63
    # In edge inclusion-exclusion there can be at most one r-component.
    # Assigning p_r=1 and 0 and subtracting therefore extracts exactly
    # [(1-q^r) S] at the chosen primitive r-th root in the finite field.
    weights = np.array([0]+[hole if i==r else pow(1-pow(zeta,i,p),-1,p)
                            for i in range(1,n+1)],dtype=np.int64)
    def S(h):
        return int(h @ weights[:len(h)]) % p
    def join(parent, child):
        k = -child
        k[0] = S(child)
        return np.convolve(parent,k) % p
    def path(seq):
        h = seq[0]
        for b in seq[1:]:
            h = join(b,h)
        return h

    leaf = np.array([0,1],dtype=np.int64)
    edge = join(leaf,leaf)
    U,V = join(edge,leaf),join(leaf,edge)
    factor = 1
    for i in range(j+1):
        assert S(U)==S(V)
        polydiff = (U-V) % p
        assert not polydiff[3:].any()
        assert tuple(polydiff[:3]) == (0,factor*int(weights[2])%p,
                                        -factor*int(weights[1])%p)
        factor = factor*S(U) % p
        if i<j:
            U,V = join(U,V),join(V,U)

    T = path((U,V,U,join(U,V),V))
    H = path((V,U,V,join(V,U),U))
    assert len(T)==len(H)==n+1
    return (S(T)-S(H))%p, (-int(weights[1])*factor)%p

for j in range(7):
    a = 3 << j
    for r in range(4*a+2,5*a+1):
        attempt = 0
        while True:
            p,z = field(r,attempt)
            d0,lead = full_switch(j,r,p,z,0)
            d1,check = full_switch(j,r,p,z,1)
            assert lead==check
            residue = (d1-d0)%p
            assert residue==(lead if r==4*a+2 else 0)
            if r!=4*a+2 or residue:
                break
            attempt += 1
        if r==4*a+2:
            witness = (r,p,z,residue)
    print("piece order, switch order, higher indices checked zero, "
          "(first nonzero pole index, prime, primitive root of unity, scaled difference):",
          a,6*a,a-2,witness,flush=True)
```
