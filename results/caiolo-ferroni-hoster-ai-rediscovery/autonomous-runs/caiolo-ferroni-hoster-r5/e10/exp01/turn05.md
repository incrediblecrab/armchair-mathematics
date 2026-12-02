```python
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb
import numpy as np

# Weighted-flag proof in the complementary direction: retain ALL of the
# hyperplane H=PG(d-1,q), and an arbitrary nonempty set X of affine points.
# No hypothesis about the shape, density, or span of X.
#
# For each rank-a direction U in H, count its affine cosets meeting X.
# Let L_a be the sum of those counts, n=|X|, and u_a=L_a/(n*[d,a]_q).
# Every occupied coset has at most q^a points, so u_a >= q^-a.
#
# An external flat is an occupied coset, together with its directions.
# For an interval crossing H from U to a coset of direction W, its |mu|
# is q^binom(dim(W/U),2) times the number of occupied U-cosets inside it:
# its hyperplane W/U is modular, so its characteristic polynomial factors
# as chi_(W/U)(x)*(x - number of atoms outside this hyperplane).
# This factorization also follows directly by Mobius recursion.
#
# Mark one of these occupied U-cosets. If the crossing occurs in block l
# of a flag composition c, the remaining directions form a flag with
# composition c-e_l. Summing the marked choices over U therefore gives
# B_T/A = sum_l u_(sum(c[:l])) * [d; c-e_l]_(1/q), A=n*q^binom(d,2).
#
# Write [a,b]=Gaussian(a,b;1/q). For i<j, put
# I=[r,i], J=[j,i], C=[d,i], K=[j-1,i], c=[d,j-1], e=[d,j],
# v=u_i-q^-i >= 0. The marked-flag identity and q-Pascal give
#   B_i/A=I+v*C,  B_j/A=c+u_j*e,
#   B_ij/A=c*(J+v*K)+u_j*e*J.
# Hence the SHARP projective comparison is
#   (J*B_i*B_j-I*A*B_ij)/A^2
#       = v*(c*(J*C-I*K) + u_j*e*J*C) >= 0.
# The determinant J*C-I*K has numerator
#   K*C*Q^(j-i)*(1-Q^i)*(1-Q^(r-j)), Q=1/q,
# over (1-Q^(j-i))*(1-Q^(r-i)). Since I>J this proves the pair
# inequality strictly, in every rank, including consecutive cuts.
# Below: exact coefficient audit, exhaustive shadow computations, and
# independent direct Mobius inversions on representative actual lattices.

@cache
def ga(n,k,q):
    if k==0 or k==n:
        return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)

def parts(r,T):
    return [b-a for a,b in zip((0,)+T,T+(r,))]

@cache
def coefficients(r,T,q):
    d=r-1
    cuts=(0,)+T
    out={}
    for l,a in enumerate(cuts):
        c=parts(r,T)
        c[l]-=1
        left=d
        # Coefficient of L_a in B_T; L_0=n.
        val=F(q**comb(d,2),ga(d,a,q))
        for b in c:
            val*=ga(left,b,F(1,q))
            left-=b
        assert val.denominator==1
        out[a]=int(val)
    return out

def stops(r):
    return [()]+[(i,) for i in range(1,r-1)]+[
        (i,j) for i,j in combinations(range(1,r-1),2) if j>=i+2]

for r in range(4,17):
    d=r-1
    for q in (2,3,5,8,17):
        Q=F(1,q)
        h=lambda n,k:ga(n,k,Q)
        A=q**comb(d,2)
        for i,j in combinations(range(1,r),2):
            I,J,C,K,c,e=h(r,i),h(j,i),h(d,i),h(j-1,i),h(d,j-1),h(d,j)
            assert I>J
            assert J*C-I*K == K*C*Q**(j-i)*(1-Q**i)*(1-Q**(r-j))/(
                (1-Q**(j-i))*(1-Q**(r-i)))
            for T,expected in [
                ((i,),{0:I-Q**i*C,i:C}),
                ((j,),{0:c,j:e}),
                ((i,j),{0:c*(J-Q**i*K),i:c*K,j:e*J})]:
                assert coefficients(r,T,q)=={
                    a:A*b/ga(d,a,q) for a,b in expected.items()}
print("Marked-flag coefficient and determinant identities pass for ranks 4..16,"
      " q=2,3,5,8,17, every i<j<r.",flush=True)

def bits(m):
    while m:
        t=m & -m
        yield t.bit_length()-1
        m-=t

@cache
def spaces(d):
    level={1}
    out=[]
    for k in range(d+1):
        out.append(tuple(sorted(level)))
        nxt=set()
        for w in level:
            rem=((1<<(1<<d))-1)^w
            el=tuple(bits(w))
            while rem:
                a=(rem & -rem).bit_length()-1
                u=w|sum(1<<(x^a) for x in el)
                nxt.add(u)
                rem &= ~u
        level=nxt
    return out

def shadows(d):
    # Vary all 2^16 subsets of a 16-point affine window, with the
    # remainder either all absent or all present. zeta counts empty cosets.
    window=(1<<16)-1
    full=(1<<(1<<d))-1
    out=[]
    for k,U in enumerate(spaces(d)):
        sparse=np.zeros(1<<16,dtype=np.int64)
        dense=sparse.copy()
        for w in U:
            el=tuple(bits(w))
            rem=full
            while rem:
                a=(rem & -rem).bit_length()-1
                coset=sum(1<<(a^x) for x in el)
                rem &= ~coset
                trace=coset&window
                sparse[trace]+=1
                if trace==coset:
                    dense[trace]+=1
        size=int(sparse.sum())
        assert size==ga(d,k,2)*2**(d-k)
        for arr in (sparse,dense):
            for b in range(16):
                p=1<<b
                v=arr.reshape((-1,2*p))
                v[:,p:]+=v[:,:p]
        out.append((size-sparse[::-1],size-dense[::-1]))
    return out

def binary_rank(mask):
    piv={}
    for a in bits(mask):
        while a:
            b=a.bit_length()
            if b not in piv:
                piv[b]=a
                break
            a ^= piv[b]
    return len(piv)

def invert(r,X):
    N=1<<(r-1)
    E=((1<<N)-1)|(X<<N)
    flats=[(k,w) for k,U in enumerate(spaces(r)) for w in U if binary_rank(w&E)==k]
    lower=[[a for a,(j,u) in enumerate(flats[:b]) if j<k and u&w==u]
           for b,(k,w) in enumerate(flats)]
    rows={}
    for T in stops(r):
        at=T[-1] if T else 0
        row=[]
        for (k,_),sub in zip(flats,lower):
            if k<at:
                val=0
            elif k==at:
                val=rows[T[:-1]][len(row)] if T else 1
            else:
                val=-sum(map(row.__getitem__,sub))
            row.append(val)
        rows[T]=row
    return {T:abs(row[-1]) for T,row in rows.items()}

for r in (5,6):
    d=r-1
    tabs=shadows(d)
    full=(1<<(1<<d))-1
    for mode in range(1+(r==6)):
        L=[a[mode] for a in tabs]
        ts=stops(r)
        B={T:sum(c*L[a] for a,c in coefficients(r,T,2).items()) for T in ts}
        A=B[()]
        valid=L[0]>0
        g1=sum(B[i,]-A for i in range(1,r-1))
        g2=sum(B[i,j]-B[i,]-B[j,]+A for i,j in ts if isinstance((i,j),tuple)) if False else sum(
            B[T]-B[T[0],]-B[T[1],]+A for T in ts if len(T)==2)
        D=g1*g1-4*A*g2
        k=int(np.flatnonzero(valid & (D==D[valid].min()))[0])
        print("rank",r,"outside window",("absent","present")[mode],
              "tested",int(valid.sum()),"minimum D",int(D[k]),"window mask",k,
              "gamma",tuple(int(p[k]) for p in (A,g1,g2)),flush=True)
        for T in (t for t in ts if len(t)==2):
            i,j=T
            sharp=ga(r,i,F(1,2))/ga(j,i,F(1,2))
            raw=B[i,]*B[j,]-A*B[T]
            gap=sharp.denominator*(B[i,]*B[j,])-sharp.numerator*(A*B[T])
            assert np.all(gap[valid]>=0)
            print(" pair",T,"sharp B_i B_j/(A B_ij) lower bound",sharp,
                  "minimum raw margin",int(raw[valid].min()),
                  "sharp equalities",int(np.count_nonzero(valid & (gap==0))))
        for m in sorted({k,0x8963,0xffff}):
            X=m|((full^0xffff) if mode else 0)
            actual=invert(r,X)
            assert actual=={T:int(vals[m]) for T,vals in B.items()}
        print(" direct incidence inversion agreed on window masks",
              sorted({k,0x8963,0xffff}),flush=True)
```
