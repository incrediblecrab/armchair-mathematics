```python
from fractions import Fraction as F
from collections import Counter

# Q_m: binary m-by-m matrices; X~Y iff rank(X-Y)=1. Rank is distance.
# This tests every admissible cover parameter of these quotients, not a
# sample of the middle parameters: C_m > k/2 rules out every odd d.
counts = Counter()
first = None
for m in range(4, 33):
    w = 1 << m
    B = [(w-(1<<j))**2 for j in range(m)]
    C = [0]+[(1<<(j-1))*((1<<j)-1) for j in range(1,m+1)]
    k, d = B[0], 2*m
    assert 2*C[m]>k and C[m]%2==0
    assert C[m-1]<=C[m]//2<=B[m-1] and C[m]<=k
    a = [k-B[j]-C[j] for j in range(m)]
    assert a[1]>0
    denom = [1]
    for b in B:
        denom.append(denom[-1]*b)

    # Even cover: u_m=0. Top root of the leading m-layer block is
    # theta_1 by interlacing/reflection of the full tridiagonal matrix.
    def minors(z,s):
        p = [1,z-s*a[0]]
        for j in range(1,m):
            p.append((z-s*a[j])*p[-1]-s*s*B[j-1]*C[j]*p[-2])
        return p
    lo,hi,s = 0,k,1
    for bit in range(1,241):
        z=lo+hi
        s*=2
        p=minors(z,s)
        if min(p[:-1])>0 and p[-1]==0:
            lo=hi=z
        elif min(p)>0:
            lo,hi=2*lo,z
        else:
            lo,hi=z,2*hi
        if bit%32 and lo!=hi:
            continue
        p,r=minors(lo,s),minors(hi,s)
        if min(p[:-1])<=0:
            continue
        # Above their largest roots the proper monic minors are increasing.
        l=[F(p[j],s**j*denom[j]) for j in range(m)]
        h=[F(r[j],s**j*denom[j]) for j in range(m)]
        rows=[]
        for i in range(m+1,d-1):
            j=d-i
            intervals=[(i*i*(1+l[v])-(d-v)**2*(1+h[j]),
                        i*i*(1+h[v])-(d-v)**2*(1+l[j])) for v in (1,0)]
            signs=tuple(1 if L>0 else -1 if H<0 else 0 if L==H==0 else None
                        for L,H in intervals)
            rows.append((i,signs,intervals))
        if any(None in signs for _,signs,_ in rows):
            continue
        wins=[i for i,signs,_ in rows if signs==(1,1)]
        if wins and first is None:
            i= wins[0]
            I=next(I for j,_,I in rows if i==j)
            first=(m,d,C[m]//2,i, (F(lo,s),F(hi,s)),
                   [(int((L*1000).__floor__()),int((H*1000).__ceil__())) for L,H in I])
        counts.update(signs for _,signs,_ in rows)
        print("m",m,"winning interior indices",wins)
        break
    else:
        raise ArithmeticError(("unresolved",m))
print("sign counts",dict(counts))
print("first formal win: m,d,b_m,i,theta interval,bounds on 1000*D:",first)

# Exact voltage obstruction: write T_s for the permutation of lift vertices
# taking the unique neighbor in direction s. Each T_s is an involution.
# Voltage zero on every square makes the T_s commute. Zero on a triangle
# makes T_(u,v) additive in u at fixed v, and additive in v at fixed u;
# here the direction (u,v) denotes the rank-one matrix u*v^T over GF(2).
# Compute the remaining dimension using a subset of triangle equations.
for m in (4,5,6):
    w=1<<m
    def var(u,v):
        return (u-1)*(w-1)+(v-1)
    basis={}
    for u in range(1,w):
        for v in range(1,w):
            if u.bit_count()>1:
                b=u&-u
                split=((u,v),(u^b,v),(b,v))
            elif v.bit_count()>1:
                b=v&-v
                split=((u,v),(u,v^b),(u,b))
            else:
                continue
            row=sum(1<<var(x,y) for x,y in split)
            while row:
                p=row.bit_length()-1
                if p not in basis:
                    basis[p]=row
                    break
                row^=basis[p]
    nvars=(w-1)**2
    assert nvars-len(basis)==m*m
    print("directions, GF(2) triangle rank, free generators:",nvars,len(basis),nvars-len(basis))

# In every size the same splits express every T_(u,v) as a product of the
# m^2 commuting involutions T_(e_i,e_j). An orbit thus has at most 2^(m^2)
# vertices, whereas a connected double cover must have 2^(m^2+1).
# The argument also works for rectangular binary matrices.
```
