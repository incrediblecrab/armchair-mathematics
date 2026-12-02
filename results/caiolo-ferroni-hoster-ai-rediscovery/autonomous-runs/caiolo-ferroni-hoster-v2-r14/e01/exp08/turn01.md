```python
from itertools import product
from math import comb
from fractions import Fraction
import numpy as np

def disc(g):
    d, c, b, a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def profile_counter(h):
    B = [0 if j == 0 else 4 if j.bit_count() == 1 else
         h if j.bit_count() == 2 and j != 12 else 8 for j in range(16)]
    assert all(B[s] + B[t] >= B[s | t] + B[s & t] for s,t in product(range(16), repeat=2))
    assert all(B[s] <= B[s | t] for s,t in product(range(16), repeat=2))
    def rank(v):
        return min(B[j] + sum(v[i] for i in range(4) if not (j >> i & 1))
                   for j in range(16))
    # Label 4 means full. Counts above 4 can be capped at 4 in the rank formula.
    ranks = {v:rank(v) for v in product(range(5), repeat=4)}
    flats = [v for v,r in ranks.items()
             if all(ranks[v[:i] + (v[i]+1,) + v[i+1:]] > r
                    for i in range(4) if v[i] < 4)]
    P = np.array(flats)
    groups = [np.array([j for j,v in enumerate(flats) if ranks[v] == r])
              for r in range(9)]
    print("h", h, "flat profile counts by rank", list(map(len,groups)), flush=True)
    ix = {(r,s): np.ix_(groups[r],groups[s]) for r in range(1,9) for s in range(1,r)}
    cache = {}
    def factor(i,n):
        if (i,n) not in cache:
            vals = [0,1,2,3,n]
            tab = np.array([[comb(a,b) if b<=a else 0 for b in vals] for a in vals],
                           dtype=np.int64)
            cache[i,n] = tab[P[:,i,None],P[None,:,i]]
        return cache[i,n]
    def gamma(n):
        # Used only at small grid sizes; every partial flag extends to a maximal
        # flag, determined by its first seven cover labels, so counts fit int64.
        assert sum(n)**7 * 128 < 2**63
        M = factor(0,n[0])*factor(1,n[1])*factor(2,n[2])*factor(3,n[3])
        F = {}
        for r in range(1,9):
            A = np.ones((len(groups[r]),1<<(r-1)),dtype=np.int64)
            for s in range(1,r):
                A[:,1<<(s-1):1<<s] = M[ix[r,s]] @ F[s]
            F[r] = A
        beta = list(map(int,F[8][0]))
        for i in range(7):
            for m in range(128):
                if m >> i & 1:
                    beta[m] -= beta[m^(1<<i)]
        assert min(beta) >= 0
        return tuple(sum(beta[127^m] for m in range(64)
                         if not (m & (m<<1)) and m.bit_count()==k) for k in range(4))
    return gamma

def along(A,T,i):
    return np.moveaxis(np.tensordot(T,A,axes=(1,i)),0,i)

def differences(A):
    for i in range(4):
        k = A.shape[i]
        T = np.array([[(-1)**(a-b)*comb(a,b) if b<=a else 0 for b in range(k)]
                      for a in range(k)],dtype=object)
        A = along(A,T,i)
    return A

def stats(A):
    v = list(A.flat)
    pos = [x for x in v if x>0]
    return (len(v),sum(x<0 for x in v),v.count(0),min(pos,default=None),max(pos,default=None))

for h in (6,7):
    gamma = profile_counter(h)
    sample = (5,8,6,7)
    gs = gamma(sample)
    print("unequal example",h,sample,gs,"D",disc(gs),flush=True)
    A = np.empty((4,4,4,4,4),dtype=object)
    grid = []
    for I in product(range(4),repeat=4):
        n = tuple(5+j for j in I)
        g = gamma(n)
        A[I] = g
        grid.append((disc(g),n))
    print("grid D extrema",min(grid),max(grid),flush=True)

    # Convert the 5..8 grid to coefficients of prod_i binom(n_i-4, k_i).
    # In a descending flag each block first leaves full at some size k<=3;
    # only that transition involves n_i, via binom(n_i,k).
    shift = np.array([[4,-6,4,-1],[1,0,0,0],[0,1,0,0],[0,0,1,0]],dtype=object)
    for i in range(4):
        A = along(A,shift,i)
    C = differences(A)
    assert tuple(C[0,0,0,0]) == gamma((4,4,4,4))
    def evaluate(n):
        V = C
        for ni in n:
            V = np.tensordot([comb(ni-4,k) if ni-4>=k else 0 for k in range(4)],
                             V,axes=(0,0))
        return tuple(V)
    assert evaluate((4,9,10,6)) == gamma((4,9,10,6))
    print("gamma Newton stats (total,negative,zero,min+,max+)",
          [stats(C[...,k]) for k in range(4)],flush=True)

    # Seek two rational separators working for the entire unbounded family.
    rows = [tuple(row) for row in C.reshape(-1,4) if any(row)]
    tested = sorted({Fraction(p,q) for q in range(1,81) for p in range(1,q+1)},
                    key=lambda f:(f.denominator,f.numerator))
    def signedvals(f,sgn):
        p,q = f.numerator,f.denominator
        return [sgn*(q**3*d-p*q*q*c+p*p*q*b-p**3*a) for d,c,b,a in rows]
    prev = None
    for sgn in (-1,1):
        for f in tested:
            if prev is not None and f<=prev:
                continue
            vals = signedvals(f,sgn)
            if min(vals)>=0 and vals[0]>0:
                print("separator at",-f,"sign",sgn,"nonzero rows",len(rows),
                      "min signed scaled coeff",min(vals),"base",vals[0],flush=True)
                prev=f
                break
        else:
            print("no common separator found for sign",sgn,flush=True)
            break

    # Discriminant has coordinate degree <=12. Its entire Newton expansion
    # follows by exact differences on 4..16; nonnegative coefficients and a
    # positive constant suffice on all integer block sizes, not just the grid.
    T = np.array([[comb(j,k) if k<=j else 0 for k in range(4)] for j in range(13)],
                 dtype=object)
    V = C
    for i in range(4):
        V = along(V,T,i)
    D = disc(tuple(V[...,k] for k in range(4)))
    N = differences(D)
    print("D base",N[0,0,0,0],"D Newton stats",stats(N),flush=True)
    if np.any(D<=0):
        idx = next(i for i in np.ndindex(D.shape) if D[i]<=0)
        print("nonpositive D",tuple(4+j for j in idx),tuple(V[idx]),D[idx],flush=True)
```
