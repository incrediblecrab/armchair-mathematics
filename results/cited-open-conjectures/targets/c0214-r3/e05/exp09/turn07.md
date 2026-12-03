```python
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial

def blocks(c,a,w,b,v):
    r = a+b+c
    rows = ([(r+w-3,r+w+v-4)]*b + [(r-1,r+w-2)]*a
            + [(i,r) for i in range(a+b+1,r+1)])
    return (tuple(y-i+1 for i,(x,y) in enumerate(rows,1)),
            tuple(x-i for i,(x,y) in enumerate(rows,1) if x>i))

core = ((13,12,11,9,8,7,6,5,4,3,2),(7,3,2))
def strip(E,N):
    C,R = N+15,N+15+E
    rows = [(R-1,R)]*N+[(C-1,R)]*2
    return (tuple(y-i+1 for i,(x,y) in enumerate(rows,1))+core[0],
            tuple(x-i for i,(x,y) in enumerate(rows,1))+core[1])

def pf(M):
    n = len(M)
    if n == 0:
        return 1
    prev = sign = 1
    for i in range(0,n-2,2):
        if not M[i][i+1]:
            j = next((j for j in range(i+2,n) if M[i][j]),None)
            if j is None:
                return 0
            M[i+1],M[j] = M[j],M[i+1]
            for row in M:
                row[i+1],row[j] = row[j],row[i+1]
            sign = -sign
        p = M[i][i+1]
        for j in range(i+2,n):
            u,v = M[i][j],M[i+1][j]
            for l in range(j+1,n):
                z = p*M[j][l]-u*M[i+1][l]+v*M[i][l]
                M[j][l],M[l][j] = z//prev,-(z//prev)
        prev = p
    return sign*M[-2][-1]

def path_matrices(lam,mu,d):
    k,m = len(lam),len(mu)
    h = k-m
    sink = [2*j+1 if j<m else j+m for j in range(k)]
    n = k+m+h%2
    K = [[0]*k for _ in range(k)]
    Bsum = [0]*k
    # In increasing distance q below the largest allowed start height,
    # earlier rows in this loop correspond to later sources in path order.
    for q in range(d+h):
        B = [comb(L-1+q+j+1-k,L-1) for j,L in enumerate(lam)]
        for i in range(k):
            if B[i] or Bsum[i]:
                for j in range(i+1,k):
                    K[i][j] += B[i]*Bsum[j]-Bsum[i]*B[j]
        Bsum = [x+y for x,y in zip(Bsum,B)]
        t = q-h+2
        if t<0 or t>d+1:
            continue
        M = [[0]*n for _ in range(n)]
        for i,x in enumerate(mu):
            for j,L in enumerate(lam):
                H = t+j-i-1
                if L>=x and H>=0:
                    v = comb(L-x+H,H)
                    M[2*i][sink[j]],M[sink[j]][2*i] = v,-v
        for i,ii in enumerate(sink):
            if h%2:
                M[ii][-1],M[-1][ii] = Bsum[i],-Bsum[i]
            for j in range(i+1,k):
                jj = sink[j]
                M[ii][jj],M[jj][ii] = K[i][j],-K[i][j]
        # Interleaving each fixed source with its sink absorbs the
        # (-1)^(m choose 2) sign of the fixed-source Pfaffian.
        yield t,M,sink

def most_difficult(name,shape,expected):
    lam,mu = shape
    d,m = sum(lam)-sum(mu),len(mu)
    vals = []
    for t,M,sinks in path_matrices(lam,mu,d):
        assert t==len(vals)
        if not t and name.startswith("strip"):
            a = []
            for j in sinks[1:]:
                ix = [i for i in range(len(M)) if i not in (sinks[0],j)]
                # Full normalized first-sink cofactors, obtained directly
                # from the signed Pfaffian minors, not the kernel recurrence.
                a.append((-1)**(m+sinks[0]+j+1)*pf([[M[u][v] for v in ix] for u in ix]))
            N = len(lam)-13
            print(name,"normalized core-tail cofactors",a[N+1:],
                  "prefix multipliers",sorted(set(
                      a[j-1]*(-1)**(m-j) for j in range(1,N+2))),flush=True)
        vals.append(pf(M))
    assert len(vals)==d+2 and vals[:2]==[0,1]
    diff,fall = vals,[1]
    D = factorial(d)
    scaled = [0]*(d+1)
    for k in range(d+1):
        q = diff[0]*(D//factorial(k))
        for j,x in enumerate(fall):
            scaled[j] += q*x
        fall = [x-k*y for x,y in zip([0]+fall,fall+[0])]
        diff = [y-x for x,y in zip(diff,diff[1:])]
    assert diff==[0] and scaled[0]==0 and sum(scaled)==D
    der = Fraction(scaled[1],D)
    assert der==expected,(name,der,expected)
    print(name,"cells",d,"F(2..4)",vals[2:5],"F'(0)",der,
          "positive",sum(x>0 for x in scaled[1:]),"of",d,
          "nonpositive degrees",[i for i in range(1,d+1) if scaled[i]<=0],flush=True)

most_difficult("seed",blocks(5,3,5,2,4),Fraction(147571,8562829275))
most_difficult("strip(4,3)",strip(4,3),Fraction(56963219153,554093421106024800))
most_difficult("blocks grid minimum",blocks(7,5,7,4,7),Fraction(10362706243,1537224456471228525))
most_difficult("strip(32,32)",strip(32,32),
               Fraction(18609495192575111646612902549726027107,
                        42269047332464716452537758682616593368603640603453173591523600))
```
