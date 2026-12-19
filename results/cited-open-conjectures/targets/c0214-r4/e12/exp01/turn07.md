```python
from fractions import Fraction
from math import comb, factorial, lcm
from operator import mul
from time import monotonic

def pfaffian(A):
    n = len(A)
    assert n % 2 == 0
    prev = sign = 1
    for i in range(0,n-2,2):
        j = next((j for j in range(i+1,n) if A[i][j]),None)
        if j is None:
            return 0
        if j != i+1:
            A[j],A[i+1] = A[i+1],A[j]
            for row in A:
                row[j],row[i+1] = row[i+1],row[j]
            sign = -sign
        p = A[i][i+1]
        for j in range(i+2,n):
            for k in range(j+1,n):
                num = p*A[j][k]-A[i][j]*A[i+1][k]+A[i][k]*A[i+1][j]
                v,rem = divmod(num,prev)
                assert rem==0
                A[j][k],A[k][j] = v,-v
        prev = p
    return sign*A[-2][-1]

def contracted(L,M,e,h):
    b,k,r = L[0],len(M),len(L)
    s = b+e
    D = 2*(s+h)-1
    g = [0]*r
    for i in range(r-2,-1,-1):
        if i<k:
            g[i+1] = -sum(comb(L[j]-M[i]+j-i-1,j-i-1)*g[j]
                          for j in range(i+2,r) if L[j]>=M[i])
        else:
            g[i+1] = (-1)**(i-k)-sum(comb(L[j]+j-i-2,j-i-1)*g[j]
                                     for j in range(i+2,r))
    den = lcm(*range(1,D+1))
    v = [0]
    P,Q = 0,1
    for u in range(D):
        x = comb(u+s-1-k,s+h-1)
        y = g[1]*(comb(u+s-2-k,s-3)+(-1)**h*comb(u+s-2-k,s+h-2))
        y += sum(g[j]*comb(u+L[j]-1+j-k,L[j]-1) for j in range(2,r))
        v.append(v[-1]+x*Q-y*P)
        P,Q = P+x,Q+y
    return Fraction(sum((-1)**(h+k+t-1)*comb(D,t)*(den//t)*v[t]
                        for t in range(1,D+1)),den)

def full_check(L,M,e,h,expected=None):
    s,r,k = L[0]+e,len(L),len(M)
    la = tuple(range(s+h,s,-1))+(s,s-1)+L[2:]
    mu = tuple(range(s+h-2,s-2,-1))+M
    n,d = sum(la)-sum(mu),r-k
    assert n==sum(L)-sum(M)+2*(e+h)
    def paths(dx,dy):
        return comb(dx+dy,dx) if min(dx,dy)>=0 else 0
    # q[z] is the path row for a free diagonal source. Keeping every
    # ordered minor, not just its first derivative, gives actual P(t).
    raw = []
    for z in range(n+d):
        row = [paths(x-1,z-(len(la)-1-j)) for j,x in enumerate(la)]
        raw.append((row[:h+2],row[h+2:]))
    def count(t):
        f = [1]
        for j in range(1,h+2):
            f.append(-f[-1]*(t+j)//j)
        g1 = [0]+f[:-1]
        g0 = [a+(t+1)*b for a,b in zip(f,g1,strict=True)]
        def project(prefix,tail):
            return [sum(map(mul,prefix,g0)),sum(map(mul,prefix,g1))]+tail
        # Exact elimination of h fixed rows, with pivots 2,...,h+1.
        F = []
        for i,m in enumerate(M):
            row = [paths(x-m,t-1+j-h-i) for j,x in enumerate(la)]
            F.append(project(row[:h+2],row[h+2:]))
        S = [0]*r
        H = [[0]*r for _ in range(r)]
        for prefix,tail in raw[:t+d-1]:
            row = project(prefix,tail)
            for i,(x,a) in enumerate(zip(row,S,strict=True)):
                hi = H[i]
                for j in range(i+1,r):
                    hi[j] += x*S[j]-a*row[j]
            S = [a+b for a,b in zip(S,row,strict=True)]
        # Pfaffian minor summation: each d-subset of the free path rows
        # contributes its determinant once, in descending z order.
        N = k+r+d%2
        A = [[0]*N for _ in range(N)]
        for i,fixed in enumerate(F):
            A[i][k:k+r] = fixed
        for i in range(r):
            A[k+i][k+i+1:k+r] = H[i][i+1:]
            if d%2:
                A[k+i][-1] = S[i]
        for i in range(N):
            for j in range(i):
                A[i][j] = -A[j][i]
        return (-1)**(k*(k-1)//2)*pfaffian(A)

    start = monotonic()
    P = [0]+[count(t) for t in range(1,n+2)]
    v = {la[0]+1:1}
    for i,hi in enumerate(la):
        lo = mu[i] if i<len(mu) else 0
        v = {j:sum(q for u,q in v.items() if not j or j<u)
             for j in range(lo,hi+1)}
    assert P[1]==1 and P[2]==sum(v.values())
    diff,c = P,[]
    while diff:
        c.append(diff[0])
        diff = [b-a for a,b in zip(diff,diff[1:])]
    assert c.pop()==0 and len(c)==n+1 and min(c[1:])>0
    den = lcm(*range(1,n+1))
    slope = Fraction(sum((-1)**(j-1)*(den//j)*c[j] for j in range(1,n+1)),den)
    p,scale = [c[n]],1
    for j in reversed(range(n)):
        scale *= j+1
        p = [scale*c[j]-j*p[0]]+[a-j*b for a,b in zip(p,p[1:])]+[p[-1]]
    assert p[0]==0 and sum(p)==scale==factorial(n) and Fraction(p[1],scale)==slope
    fast = contracted(L,M,e,h)
    print("core",L,M,"arms",(e,h),"width",la[0],"diagonals",d,"cells",n,
          "P(2)",P[2],"slope from complete strict-chain vector",slope,
          "positive coefficients",sum(x>0 for x in p),"negative",sum(x<0 for x in p),
          "contraction agrees",slope==fast,"seconds",round(monotonic()-start,1),flush=True)
    if min(p)<0:
        print("WITNESS",la,mu,[(j,Fraction(x,scale)) for j,x in enumerate(p) if x<0],
              "complete c[0..n]",c,flush=True)
    assert slope==fast and (expected is None or slope==expected)

full_check((5,4,2,1),(2,),2,2,Fraction(8663,6126120))
full_check((150,149,134,97,61,29,16),(147,131),2,160,
           Fraction(147185036847146040767786172085012510375854577575720263915579,
                    4269749783007630982612590066288285038625711339011071388272183196561432480134401108802858497607648484084377779850726553013416319653782154033079565624348512))
L = (23,22,21,19,18,17,16,15,14,13,12,11,10,9,7,6,5,4,3,2,1)
for e,h in ((2,23),(23,2)):
    full_check(L,(18,13,8),e,h)
```
