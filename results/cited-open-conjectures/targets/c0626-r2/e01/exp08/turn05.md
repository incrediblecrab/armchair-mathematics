```python
from functools import cache
from itertools import product
from math import comb

def exact_counts(p, m, light_only=False):
    r = m*p + 1
    D = r*(p-1) + 1
    L = 2*D - 1
    h = 2*p - 2
    cap = p-1 if light_only else h
    # In base 2^(L+1), every coefficient fits in a digit: even the sum
    # of ALL indexed subsequence counts is only 2^L.
    stride = L+1
    digit = (1 << stride)-1
    modulus = 1 << (stride*(D+1))
    top = stride*D

    @cache
    def axis(A, B, z, s):
        poly = sum((comb(A,a)*comb(B,b)) << (stride*(a+b))
                   for a in range(A+1) for b in range(B+1) if (a-b)%p == z)
        return pow(poly,s,modulus)

    @cache
    def diag(C,E):
        v = [0]*p
        for c in range(C+1):
            for e in range(E+1):
                v[(c-e)%p] += (comb(C,c)*comb(E,e)) << (stride*(c+e))
        return v

    minimum = None
    checked = ties = zero = need_nonzero = 0
    for s in range(1,r):
        u = r-s
        for A,B,F,H in product(range(cap+1),repeat=4):
            d = L-s*(A+B)-u*(F+H)
            if not 2 <= d <= 2*cap or min(A,B,F,H) >= p-1:
                continue
            for w in range(2,p-1):
                axes = [(axis(A,B,(-t)%p,s)*axis(F,H,(-w*t)%p,u)) % modulus
                        for t in range(p)]
                for C in range(max(0,d-cap),min(cap,d)+1):
                    E = d-C
                    diag_polys = diag(C,E)
                    zero_residue = axes[0]*diag_polys[0]
                    all_residues = zero_residue + sum(x*y for x,y in
                                                       zip(axes[1:],diag_polys[1:]))
                    n = (all_residues >> top) & digit
                    need_nonzero += ((zero_residue >> top) & digit) == 0
                    checked += 1
                    zero += n == 0
                    if minimum is None or n < minimum:
                        minimum,ties,arg = n,1,(s,u,w,A,B,F,H,C,E)
                    elif n == minimum:
                        ties += 1

    # Independently certify the minimizer with ordinary integer arrays,
    # separating the actual diagonal net t, not just its residue.
    s,u,w,A,B,F,H,C,E = arg
    by_t = {}
    for t in range(-E,C+1):
        v = [1]+[0]*D
        for size,P,Q,wt in ((s,A,B,1),(u,F,H,w)):
            coeff = [0]*(P+Q+1)
            for a in range(P+1):
                for b in range(Q+1):
                    if (a-b+wt*t)%p == 0:
                        coeff[a+b] += comb(P,a)*comb(Q,b)
            for _ in range(size):
                new = [0]*(D+1)
                for j,q in enumerate(coeff):
                    if q:
                        for i in range(D-j+1):
                            new[i+j] += q*v[i]
                v = new
        by_t[t] = sum(comb(C,c)*comb(E,c-t)*v[D-2*c+t]
                      for c in range(max(0,t),min(C,E+t)+1)
                      if 0 <= D-2*c+t <= D)
    assert sum(by_t.values()) == minimum and s*(A+B)+u*(F+H)+C+E == L
    print(dict(p=p,m=m,light_only=light_only,D=D,L=L,tested=checked,
               N_D_zero=zero,needs_nonzero_residue=need_nonzero,
               minimum_indexed_N_D=minimum,ordered_minimizers=ties,
               first_minimizer_s_u_w_A_B_F_H_C_E=arg,by_net_t=by_t),flush=True)

exact_counts(5,2)
exact_counts(5,3)
exact_counts(7,2,light_only=True)
```
