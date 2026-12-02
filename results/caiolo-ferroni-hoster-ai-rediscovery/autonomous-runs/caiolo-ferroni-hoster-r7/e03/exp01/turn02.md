```python
from itertools import product, combinations_with_replacement
from math import comb
from fractions import Fraction
from time import monotonic
import numpy as np
import sympy as sp

# A flag remembers the last *partial* subset of each leg, even after
# that leg is filled. For a fixed tuple of these subsets, only their
# sizes q matter. Summing over the subsets at the top gives the basis
# prod_i binom(m_i,q_i). This permits a test for all excesses e_i >= 0.
def rank_masks(k, c):
    cap = tuple(2*k+i for i in c)
    R = 4*k+sum(c)
    shape = tuple(v+1 for v in cap)
    grid = np.indices(shape, dtype=np.int16)
    rank = np.full(shape, R, dtype=np.int16)
    for mask in range(16):
        I = [i for i in range(4) if (mask >> i) & 1]
        v = (0 if not I else 2 if len(I)==1 else
             3 if len(I)==2 and mask!=12 else 4)
        rhs = k*v+sum(c[i] for i in I)
        for i in range(4):
            if i not in I:
                rhs = rhs+grid[i]
        rank = np.minimum(rank,rhs)
    flat = rank < R
    for i in range(4):
        s,t = [slice(None)]*4,[slice(None)]*4
        s[i],t[i] = slice(None,-1),slice(1,None)
        flat[tuple(s)] &= rank[tuple(s)] < rank[tuple(t)]
    # States 0,...,h-1 are partial; h+q means full with footprint q.
    indices = np.ix_(*(list(range(h))+[h]*h for h in cap))
    layers = np.where(flat,rank,-1)[indices]
    return cap, R, layers

def zeta(A, cap):
    for axis,h in enumerate(cap):
        B = np.swapaxes(A,0,axis)
        C = B.copy()
        C[h:] += B[:h]
        for j in range(1,h):
            C[j] += B[0]
            for i in range(1,j):
                C[j] += comb(j,i)*B[i]
        A = np.swapaxes(C,0,axis)
    return A

def shift_basis(A, cap):
    # Vandermonde: binom(h+e,q) = sum_t binom(h,q-t) binom(e,t).
    for axis,h in enumerate(cap):
        B = np.swapaxes(A,0,axis)
        C = B.copy()
        for d in range(1,h):
            C[:-d] += comb(h,d)*B[d:]
        A = np.swapaxes(C,0,axis)
    return A

def gammas(A, bits, R):
    Z = 1 << bits
    mask = Z-1
    d = R-1
    n = d//2+1
    mat = [[comb(d-2*j,i-j) for j in range(i)] for i in range(n)]
    ans = []
    for value in A.flat:
        if not value:
            ans.append(None)
            continue
        v, f = int(value), []
        for i in range(R):
            digit = (v+Z//2) & mask
            digit -= Z//2
            f.append(digit)
            v = (v-digit) >> bits
        assert v==0 and f==f[::-1]
        g = []
        for i,row in enumerate(mat):
            g.append(f[i]-sum(b*t for b,t in zip(row,g)))
        ans.append(tuple(g))
    return ans

def homogeneous(g, p):
    # den^deg Gamma(-num/den)
    a,b = -p.numerator,p.denominator
    y,w = g[-1],1
    for u in g[-2::-1]:
        w *= b
        y = a*y+w*u
    return y

def certificate(Q):
    base = Q[0]
    Q = [q for q in Q if q is not None]
    h = len(base)-1
    margins = [min(q[0] for q in Q), min(q[-1] for q in Q)]
    if min(margins)<0 or min(base[0],base[-1])<=0:
        return None
    if h < 2:
        return (),margins
    for mesh in (1,4,16):
        pts = sorted({Fraction(j,mesh)*Fraction(2)**i
                      for i in range(-2*h-5,h+5) for j in range(mesh,2*mesh)})
        groups = [[Fraction(0)]]
        for p in pts:
            v = homogeneous(base,p)
            if not v:
                continue
            if (v<0) != bool((len(groups)-1)%2):
                groups.append([])
            groups[-1].append(p)
        if len(groups) != h+1:
            continue
        seps, ms = [], []
        for i in range(1,h):
            group = groups[i]
            middle = len(group)//2
            for j in sorted(range(len(group)),key=lambda j:abs(j-middle)):
                p = group[j]
                sign = (-1)**i
                if all(sign*homogeneous(q,p)>=0 for q in Q):
                    seps.append(str(p))
                    ms.append(min(sign*homogeneous(q,p) for q in Q))
                    break
            else:
                break
        if len(seps)==h-1:
            return tuple(seps),[margins[0],*ms,margins[1]]
    return None

def test(k,c):
    cap,Rmax,ranks = rank_masks(k,c)
    Rmin = 3*k+1
    # In a forward difference of order t there are at most 2^sum(t)
    # signed sample terms. At those samples n <= 2 sum(cap), and each
    # Chow coefficient is <= 2^R n^R by the maximal-chain labeling.
    bits = 8+sum(cap)+Rmax*(2+(2*sum(cap)).bit_length())
    top = tuple(slice(h,2*h) for h in cap)
    unit = np.zeros(ranks.shape,dtype=object)
    unit[(0,)*4] = 1
    S = zeta(unit,cap)
    H = S.copy()
    result = []
    for r in range(1,Rmax+1):
        if r>=Rmin:
            Q = gammas(shift_basis(H[top],cap),bits,r)
            cert = certificate(Q)
            result.append((r,sum(q is not None for q in Q),cert))
            if c==(0,0,0,0) and r==4*k:
                print("anchor gamma",k,c,r,Q[0],flush=True)
                if k==2:
                    f = [sum(v*comb(r-1-2*j,i-j) for j,v in enumerate(Q[0])
                             if 0<=i-j<=r-1-2*j) for i in range(r)]
                    assert f==[6150,994155,13814967,45488497,45488497,13814967,994155,6150]
            if cert is None:
                # A failed common separator is not a root deficit.
                x=sp.Symbol("x")
                inds=list(np.ndindex(cap))
                for e in [(0,0,0,0),(0,3,1,2),(3,0,2,1),(3,3,3,3),(20,1,12,0)]:
                    g=[0]*((r-1)//2+1)
                    for a,q in zip(inds,Q):
                        if q is None or any(t>s for t,s in zip(a,e)):
                            continue
                        w=1
                        for t,s in zip(a,e):
                            w*=comb(s,t)
                        for i,v in enumerate(q):
                            g[i]+=w*v
                    p=sp.Poly.from_list(g[::-1],x).sqf_part()
                    count=p.count_roots(-sp.oo,0)
                    if count != p.degree() or p.eval(0)==0:
                        print("INVESTIGATE",k,c,e,r,g,p.degree(),count,flush=True)
        if r==Rmax:
            break
        # F_r = x H_r + S_r is the unconstrained augmented row.
        # Only actual rank-r flats contribute to the next zeta sum.
        F = (H << bits)+S
        Zr = zeta(np.where(ranks==r,F,0),cap)
        S,H = Zr-S,Zr-F
    return result

zero=(0,)*4
pair=list(combinations_with_replacement(range(3),2))
cs=[p+q for p in pair for q in pair]
todo=[(2,zero),(3,zero),(2,(0,2,1,2)),(3,(0,1,1,2))]
todo += [(k,c) for k in (2,3) for c in sorted(cs,key=lambda c:(len(set(c)),-sum(c)),reverse=True)
         if (k,c) not in todo]
start=monotonic()
for k,c in todo:
    if monotonic()-start>235:
        print("stopping before next (k,c)",k,c,flush=True)
        break
    t=monotonic()
    res=test(k,c)
    print("k,c",k,c,"certified ranks",[r for r,n,cert in res if cert is not None],
          "failed ranks",[r for r,n,cert in res if cert is None],
          "full rank (R,#nonzero Newton terms,(separator magnitudes,margins))",res[-1],
          "seconds",round(monotonic()-t,2),flush=True)
```
