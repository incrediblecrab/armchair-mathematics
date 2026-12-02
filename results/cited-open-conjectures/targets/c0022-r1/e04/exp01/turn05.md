```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache

# Hermitian forms graphs: vertices are m-by-m Hermitian matrices over F4,
# adjacent when their difference has rank one. Distance is rank difference.
# Test all admissible middle parameters, batching intervals of t only if
# the exact root bounds certify both signs at every index throughout.
totals = Counter()
first = None
winning_sizes = []
for m in range(4, 25):
    k = (4**m-1)//3
    B = [(4**m-4**j)//3 for j in range(m)]
    C = [0]+[2**(j-1)*(2**j-(-1)**j)//3 for j in range(1,m+1)]
    a = [k-B[j]-C[j] for j in range(m)]
    den = [1]
    for b in B:
        den.append(b*den[-1])
    assert min(a)>=0 and max(a)>0

    @lru_cache(None)
    def enclosure(d,t,bits):
        odd = d%2
        diag = a+([k-C[m]-2*t] if odd else [])
        def minors(z,s):
            p = [1,z-s*diag[0]]
            for j in range(1,len(diag)):
                p.append((z-s*diag[j])*p[-1]-s*s*B[j-1]*C[j]*p[-2])
            return p
        lo,hi,s = 0,k,1
        for _ in range(bits):
            z,ss = lo+hi,2*s
            p = minors(z,ss)
            if min(p[:-1])>0 and p[-1]==0:
                lo=hi=z
                s=ss
                break
            if min(p)>0:
                lo,hi=2*lo,z
            else:
                lo,hi=z,2*hi
            s=ss
        l,h=minors(lo,s),minors(hi,s)
        if min(l[:-1])<=0:
            return None
        return ([F(v,s**j*den[j]) for j,v in enumerate(l[:-1])],
                [F(v,s**j*den[j]) for j,v in enumerate(h[:-1])],
                (F(lo,s),F(hi,s)))

    def batch(d,t0,t1):
        global first
        for bits in (64,112,192,320):
            # Increasing t decreases the last diagonal of the symmetric
            # antisymmetric block. Its largest eigenvalue cannot increase.
            # All proper minors are independent of t and increasing above
            # their largest roots. Thus these bounds cover the whole batch.
            E = enclosure(d,t1,bits)
            G = enclosure(d,t0,bits)
            if E is None or G is None:
                continue
            l,h=E[0],G[1]
            rows=[]
            for i in range(m+1,d-1):
                I=[(i*i*(1+l[v])-(d-v)**2*(1+h[d-i]),
                    i*i*(1+h[v])-(d-v)**2*(1+l[d-i])) for v in (1,0)]
                signs=tuple(1 if L>0 else -1 if H<0 else 0 if L==H==0 else None for L,H in I)
                rows.append((i,signs,I))
            if all(None not in signs for _,signs,_ in rows):
                n=t1-t0+1
                totals['arrays']+=n
                wins=[i for i,signs,_ in rows if signs==(1,1)]
                if wins:
                    totals['winning arrays']+=n
                    if m not in winning_sizes:
                        winning_sizes.append(m)
                    if first is None:
                        I=next(I for i,_,I in rows if i==wins[0])
                        first=(m,d,t0,t1,wins[0],(E[2][0],G[2][1]),
                               [(int((L*1000).__floor__()),int((H*1000).__ceil__())) for L,H in I])
                for _,signs,_ in rows:
                    totals[signs]+=n
                return
            if t0<t1:
                mid=(t0+t1)//2
                batch(d,t0,mid)
                batch(d,mid+1,t1)
                return
        raise ArithmeticError(("undecided",m,d,t0,t1))

    t=C[m]//2
    if C[m]%2==0 and C[m-1]<=t<=B[-1] and 2*t<=k:
        batch(2*m,t,t)
    if C[m]<=min(k-C[m],B[-1]):
        batch(2*m+1,C[m],min(k-C[m],B[-1]))
    enclosure.cache_clear()

print("Hermitian quotients over F4, 4<=m<=24:",dict(totals))
print("Sizes with a simultaneous win:",winning_sizes)
print("First formal win: m,d,t_min,t_max,i,theta bounds,bounds on 1000*D:",first)

# Short-cycle voltage obstruction for this whole family. In a connected
# double whose fiber distance is >=8, all squares have voltage 0, so
# lifted steps T_(vv*) are commuting involutions. A relation with <=7 steps
# must also lift closed at every start. Compute enough such relations to
# bound the size of any orbit by the number 2^(m*m) of base vertices.
for m in (4,5,6):
    mask = sum(1<<(2*j) for j in range(m))
    def omega(v):
        a,b=v&mask,(v>>1)&mask
        return b|((a^b)<<1)
    def proj(v):
        return min(v,omega(v),omega(omega(v)))
    def mul(a,b):
        return (a if b&1 else 0)^(([0,2,3,1][a]) if b&2 else 0)
    def herm(v):
        c=[(v>>(2*j))&3 for j in range(m)]
        return sum(mul(c[i],mul(c[j],c[j]))<<(2*(i*m+j)) for i in range(m) for j in range(m))
    points=[v for v in range(1,4**m) if v==proj(v)]
    ids={v:j for j,v in enumerate(points)}
    mats={v:herm(v) for v in points}
    basis={}
    lengths=Counter()
    def relation(terms):
        row=A=0
        for v in terms:
            p=proj(v)
            row^=1<<ids[p]
            A^=mats[p]
        assert A==0 and 0<row.bit_count()<=7
        lengths[row.bit_count()]+=1
        while row:
            j=row.bit_length()-1
            if j not in basis:
                basis[j]=row
                return
            row^=basis[j]
    for v in points:
        coords=[v&(3<<(2*j)) for j in range(m) if v&(3<<(2*j))]
        if len(coords)>=3:
            a,b=coords[:2]
            c=v^a^b
            relation([a,b,c,a^b,a^c,b^c,v])
    for i in range(m):
        for j in range(i):
            a,b=1<<(2*i),1<<(2*j)
            relation([a,b,a^b,a^omega(b),a^omega(omega(b))])
    assert len(points)-len(basis)==m*m
    print("m, directions, relation lengths, rank, remaining dimensions:",
          m,len(points),dict(lengths),len(basis),len(points)-len(basis))

# In every size the seven-term relations eliminate each direction supported
# on >=3 coordinates in favor of smaller supports. Each two-coordinate line
# then supplies one five-term relation among its three mixed directions and
# two singletons. At most m+2*binom(m,2)=m^2 generators remain. No orbit can
# have the 2^(m^2+1) vertices required by a connected double.
```
