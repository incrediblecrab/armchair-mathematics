```python
from math import comb, lcm
from fractions import Fraction
from functools import cache
from itertools import groupby, combinations
from collections import Counter

X = 1 << 110
C = [(-1)**j * ((X**(j+1)-1)//(X-1)) for j in range(21)]
A = [(-X)**j for j in range(21)]
DB = [1]
for q in range(1,21):
    DB.append(-sum(comb(q,k)*C[q-k]*DB[k] for k in range(q)))

@cache
def layer(P,q):
    if not P or P[-1][1] == 0:
        return (DB[q],)
    m,s = P[-1]
    lo = [0]*s
    for k in range(min(m,s-1)+1):
        for j,z in enumerate(layer(P[:-1],q+k)[:s-k]):
            lo[j+k] += comb(m,k)*z
    top = -sum(v*C[s-j] for j,v in enumerate(lo))
    for k in range(q):
        top -= comb(q,k)*sum(z*C[s+q-j-k] for j,z in enumerate(layer(P,k)))
    return (*lo,top)

def unpack(h,r):
    coeff=[]
    for _ in range(r):
        h,z=divmod(h,X)
        coeff.append(z)
    assert h==0 and coeff==coeff[::-1] and coeff[0]>0
    g=[]
    for k in range((r-1)//2+1):
        g.append(coeff[k]-sum(z*comb(r-1-2*i,k-i) for i,z in enumerate(g)))
    return tuple(g)

def nested(n,a,u,v):
    b,c=a+u,a+v
    P=((n-c,n-c-1),(c-b,n-b-2),(b-a,n-a-3),(a,n-5))
    r=n-5
    L=layer(P,0)
    return unpack(sum(L[j]*(A[r-j]-C[r-j]) for j in range(r)),r)

# Calibrate the FULL gamma polynomial of the elongation dual, not merely
# flags through A. Elongation changes the first two zeros of a permutation
# rank word to ones. The quotient's weighted point-line flags determine
# its rank-word counts linearly; duality reverse-complements rank words.
def calibrate(n):
    rows={}
    for a in range(2,n-2):
        m=n-a
        for u in range(1,m-1):
            for v in range(u+1,m):
                k,l=v-u,m-v
                counts=Counter()
                for h,b,t in [(u,v,1),(1,v,k),(u,u+1,l),(1,u+1,l),
                              (1,2,2*k*l+l*(l-1))]:
                    counts[a,h,b]+=t
                pivot=counts.pop((a,u,v))
                g=list(nested(n,a,u,v))
                for key,mult in counts.items():
                    if mult:
                        for j,z in enumerate(rows[key]):
                            g[j]-=mult*z
                rows[a,u,v]=tuple(Fraction(z,pivot) for z in g)
    den=lcm(*(z.denominator for row in rows.values() for z in row))
    layer.cache_clear()
    return den,{k:tuple(int(den*z) for z in row) for k,row in rows.items()}

def minsplit(vals,s,k):
    # Minimum cost partition of s with at least k nonempty parts.
    dp=[0]
    for j in range(1,s):
        dp.append(min(vals[i]+dp[j-i] for i in range(1,j+1)))
    if k==2:
        return min(dp[i]+dp[s-i] for i in range(1,s))
    return min(dp[i]+dp[j]+dp[s-i-j] for i in range(1,s-1) for j in range(1,s-i))

def lower(n,V):
    out=[]
    for a in range(2,n-2):
        m=n-a
        L=[None]
        for u in range(1,m-1):
            s=m-u
            L.append(minsplit([None]+[V[a,u,u+i] for i in range(1,s)],s,2))
        # Never need a part >m-2 in a partition into at least three.
        L.append(10**250)
        out.append((minsplit(L,m,3),a))
    return min(out)

def realized(n,a,p,blocks,W,den):
    lines={tuple(sorted(b)) for b in blocks}
    pairs={e for b in lines for e in combinations(b,2)}
    assert len(pairs)==sum(comb(len(b),2) for b in lines)
    lines.update(set(combinations(range(len(p)),2))-pairs)
    d=(n-6)//2
    g=[0]*(d+1)
    for B in lines:
        v=sum(p[i] for i in B)
        for i in B:
            for j,z in enumerate(W[a,p[i],v]):
                g[j]+=z
    assert all(z%den==0 for z in g)
    return tuple(z//den for z in g)

def direct(n,a,p,blocks):
    E=(1<<n)-1
    cm=[]
    offset=a
    for u in p:
        cm.append(((1<<u)-1)<<offset)
        offset+=u
    assert offset==n
    big=[sum(1<<i for i in B) for B in blocks]
    ranks=[]
    for f in range(E+1):
        y=E^f
        t=sum(1<<i for i,c in enumerate(cm) if c&y)
        q=min(t.bit_count(),3)
        if q==3 and any(t&~b==0 for b in big): q=2
        ranks.append(f.bit_count()-5+min(y.bit_count(),2+q))
    flat=[True]*(E+1)
    for f in range(E):
        y=E^f
        while y:
            e=y&-y
            if ranks[f|e]==ranks[f]:
                flat[f]=False
                break
            y-=e
    bot=next(i for i in range(E+1) if flat[i])
    D={bot:1}
    for f in range(bot+1,E):
        if not flat[f]: continue
        v=0
        y=(f-1)&f
        while True:
            if y in D: v-=C[ranks[f]-ranks[y]]*D[y]
            if y==0: break
            y=(y-1)&f
        D[f]=v
    r=ranks[E]
    return len(D)+1,unpack(sum(z*(A[r-ranks[y]]-C[r-ranks[y]]) for y,z in D.items()),r)

grid=sorted({Fraction(k,4)*Fraction(2)**e for e in range(-22,6) for k in (4,5,6,7)})
for n in range(10,21):
    den,W=calibrate(n)
    d=(n-6)//2
    if n==12:
        a,p=3,(2,2,2,1,1,1)
        for B in [(),((0,1,2),),((3,4,5),),((0,1,2),(0,3,4),(1,3,5))]:
            val=realized(n,a,p,B,W,den)
            f,g=direct(n,a,p,B)
            assert val==g
            print("labeled dual check",n,a,p,B,"flats",f,"G",g,flush=True)
    by=[]
    for q in grid:
        f=tuple((-q.numerator)**i*q.denominator**(d-i) for i in range(d+1))
        V={k:sum(z*y for z,y in zip(row,f)) for k,row in W.items()}
        u=V[2,1,2]*(n-2)*(n-3)
        if not u: continue
        s=1 if u>0 else -1
        if s<0: V={k:-z for k,z in V.items()}
        v,a=lower(n,V)
        by.append((s,q,Fraction(v,abs(u)),a))
    groups=[list(v) for _,v in groupby(by,key=lambda t:t[0])]
    print("n",n,"degree",d,"sign runs",len(groups),"common denominator",den)
    for j,g in enumerate(groups[1:-1],1):
        good=[v for v in g if v[2]>0]
        if good:
            v=min(good,key=lambda t:(t[1].numerator.bit_length()+t[1].denominator.bit_length(),-t[2]))
        else:
            v=max(g,key=lambda t:t[2])
        print(" gap",j,"separator",-v[1],"lower/|G_uniform|",v[2],"at a",v[3],"passes",len(good))
    print(" coefficient endpoint bounds / den",
          [Fraction(lower(n,{k:row[j] for k,row in W.items()})[0],den) for j in [0,-1]],
          flush=True)
```
