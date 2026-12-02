```python
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb
import numpy as np

@cache
def ga(n,k,q):
    if k==0 or k==n:
        return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)

def stops(r):
    return [()]+[(i,) for i in range(1,r-1)]+[
        (i,j) for i,j in combinations(range(1,r-1),2) if j>=i+2]

@cache
def coeff(r,T,q):
    d=r-1
    c=[b-a for a,b in zip((0,)+T,T+(r,))]
    out={}
    for l,a in enumerate((0,)+T):
        left=d
        val=F(q**comb(d,2),ga(d,a,q))
        for t,b in enumerate(c):
            b-=int(t==l)
            val*=ga(left,b,F(1,q))
            left-=b
        assert val.denominator==1
        out[a]=int(val)
    return out

# Do not use integer "/" even when the expected result is integral:
# at a coatom the Gaussian is the Python integer 1, not a Fraction.
# Also require the coefficients to agree term by term, not just after
# substituting the shadows of one particular affine point set.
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
                lhs=coeff(r,T,q)
                rhs={a:F(A,ga(d,a,q))*b for a,b in expected.items()}
                assert lhs==rhs,(r,q,T,lhs,rhs)
print("Exact marked-flag identity checks passed, ranks 4..16 and q=2,3,5,8,17.",
      flush=True)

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

@cache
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
        B={T:sum(c*L[a] for a,c in coeff(r,T,2).items()) for T in ts}
        A=B[()]
        valid=L[0]>0
        g1=sum(B[i,]-A for i in range(1,r-1))
        g2=sum(B[T]-B[T[0],]-B[T[1],]+A for T in ts if len(T)==2)
        assert int(g1.max())**2+4*int(A.max())*int(g2.max()) < 2**63
        D=g1*g1-4*A*g2
        k=int(np.flatnonzero(valid & (D==D[valid].min()))[0])
        print("rank",r,"outside window",("absent","present")[mode],
              "tested",int(valid.sum()),"minimum D",int(D[k]),"window mask",k,
              "gamma",tuple(int(p[k]) for p in (A,g1,g2)),flush=True)
        for T in (t for t in ts if len(t)==2):
            i,j=T
            sharp=F(ga(r,i,F(1,2)),ga(j,i,F(1,2)))
            assert max(sharp.numerator*int(A.max())*int(B[T].max()),
                       sharp.denominator*int(B[i,].max())*int(B[j,].max())) < 2**63
            raw=B[i,]*B[j,]-A*B[T]
            gap=sharp.denominator*(B[i,]*B[j,])-sharp.numerator*(A*B[T])
            assert np.all(gap[valid]>=0)
            print(" pair",T,"sharp ratio bound",sharp,"minimum margin",int(raw[valid].min()),
                  "sharp equalities",int(np.count_nonzero(valid & (gap==0))))
        for m in sorted({k,0x8963,0xffff}):
            X=m|((full^0xffff) if mode else 0)
            assert invert(r,X)=={T:int(vals[m]) for T,vals in B.items()}
        print(" independent Mobius anchors",sorted({k,0x8963,0xffff}),flush=True)
```
