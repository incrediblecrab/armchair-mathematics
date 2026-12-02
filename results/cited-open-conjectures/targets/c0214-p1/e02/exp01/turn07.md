```python
from fractions import Fraction
from itertools import combinations
from math import comb, factorial

def det(A):
    A = [r[:] for r in A]
    sign = prev = 1
    for k in range(len(A)-1):
        j = next((j for j in range(k,len(A)) if A[j][k]), None)
        if j is None:
            return 0
        if j != k:
            A[k],A[j] = A[j],A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k+1,len(A)):
            for j in range(k+1,len(A)):
                A[i][j] = (pivot*A[i][j]-A[i][k]*A[k][j])//prev
        prev = pivot
    return sign*A[-1][-1]

def pfaffian(A):
    n = len(A)
    assert n % 2 == 0
    prev = sign = 1
    for k in range(0,n-2,2):
        j = next((j for j in range(k+1,n) if A[k][j]), None)
        if j is None:
            return 0
        if j != k+1:
            A[k+1],A[j] = A[j],A[k+1]
            for row in A:
                row[k+1],row[j] = row[j],row[k+1]
            sign = -sign
        pivot = A[k][k+1]
        for i in range(k+2,n):
            for j in range(i+1,n):
                num = pivot*A[i][j]-A[k][i]*A[k+1][j]+A[k][j]*A[k+1][i]
                v,rem = divmod(num,prev)
                assert rem == 0
                A[i][j],A[j][i] = v,-v
        prev = pivot
    return sign*A[-2][-1]

def paths(L,M,t,unsummed=False):
    e,p = len(L),len(M)
    m = e-p
    def count(dx,dy):
        return comb(dx+dy,dx) if min(dx,dy)>=0 else 0
    fixed = [[count(b-u,t+i-j-1) for i,b in enumerate(L,1)]
             for j,u in enumerate(M,1)]
    free = [[count(b-1,z-e+i) for i,b in enumerate(L,1)]
            for z in range(t+m-1)]
    if unsummed:
        return sum(det([list(row) for row in zip(*(fixed+list(cols)))])
                   for cols in combinations(reversed(free),m))
    f = p+(m%2)
    A = [[0]*(e+f) for _ in range(e+f)]
    prefix = [0]*e
    for v in free:
        for i in range(e):
            for j in range(i+1,e):
                A[i][j] += v[i]*prefix[j]-v[j]*prefix[i]
        prefix = [x+y for x,y in zip(prefix,v)]
    cols = fixed+([prefix] if m%2 else [])
    for i in range(e):
        for j in range(i+1,e):
            A[j][i] = -A[i][j]
        for j,col in enumerate(cols,e):
            A[i][j],A[j][i] = col[i],-col[i]
    return (-1)**(f*(f-1)//2)*pfaffian(A)

def beta_linear(L,M):
    W,e,p = L[0],len(L),len(M)
    G = {}
    cuts = []
    for i in range(e,1,-1):
        a,b = M[i-2] if i<=p+1 else 1,L[i-1]
        u = int(i>=p+2)
        row = {}
        for x in range(a,b+1):
            row[x] = u
            u += G.get(i+1,{}).get(x,0)
        G[i] = row
        if i<=p+1:
            cuts.append((b,row[b]))
    # Verify the exact inverse triangular change from nonnegative row
    # profiles to the signed cofactor functional, not just its integral.
    for i,row in G.items():
        for x,g in row.items():
            inv = sum((-1)**(j-i)*comb(L[j-1]-x+j-i,j-i)*G[j][L[j-1]]
                      for j in range(i,e+1) if L[j-1]>=x)
            assert inv == g
    seed = G[p+2]
    const = sum((-1)**(j-p-2)*comb(L[j-1]+j-p-2,j-p-2)*G[j][L[j-1]]
                for j in range(p+2,e+1))
    assert const+((e-p)%2) == 1
    def B(i,j):
        return Fraction(1,i*comb(i+j-1,i))
    def moment(k,d):
        i,j = p+k+1,W-p+d
        return B(i,j)*Fraction(i-j,i+j)
    return (B(p+1,W-p)+sum(g*moment(x-1,0) for x,g in seed.items())
            -sum(h*moment(b-1-d,d) for d,(b,h) in enumerate(cuts)))

examples = [
    ((14,13,12,11,10,9,8,7,6,5,4,3,1),(3,1)),
    ((20,17,14,12,9,7,5,4,1),(16,11,7,6,2)),
    ((48,33,27,24,17,15,12,8,5,2),(30,24,11,7,4)),
    ((96,81,62,54,39,25,18,14,9,6,2),(76,57,51,34,20)),
]
for L,M in examples:
    n = sum(L)-sum(M)
    vals = [0]+[paths(L,M,t) for t in range(1,n+2)]
    for t in (1,2,3):
        assert vals[t] == paths(L,M,t,True)
    # Strict-chain counts c_j = Delta^j Omega(0) from full positive-t
    # counts; this route never differentiates or uses the beta formula.
    row,cs = vals,[]
    for j in range(n+1):
        cs.append(row[0])
        row = [y-x for x,y in zip(row,row[1:])]
    assert row == [0] and cs[0] == 0 and min(cs[1:])>0
    assert vals[-1] == sum(c*comb(n+1,j) for j,c in enumerate(cs))
    dn = factorial(n)
    out = [0]*(n+1)
    fall,mult = [1],dn
    for j in range(1,n+1):
        fall = [x-(j-1)*y for x,y in zip([0]+fall,fall+[0])]
        mult //= j
        for d,c in enumerate(fall):
            out[d] += cs[j]*mult*c
    assert sum(out)==dn and out[0]==0
    linear = Fraction(out[1],dn)
    assert linear == beta_linear(L,M)
    bad = [i for i in range(1,n+1) if out[i]<0]
    print("lambda",L,"mu",M,"degree",n,"Omega(2)",vals[2],
          "[t]Omega",linear,"positive degrees",sum(v>0 for v in out),
          "negative degrees",bad,flush=True)
    if bad:
        print("INDEPENDENTLY REBUILDABLE CERTIFICATE: degree",bad[0],
              "coefficient",Fraction(out[bad[0]],dn),"Newton counts",cs,flush=True)
        break
```
