```python
from functools import cache
from fractions import Fraction
from math import comb, gcd, prod

probes = {
    5: [1], 6: ["1/2"], 7: [1, "1/2"], 8: [1, "1/3"],
    9: [2, 1, "1/4"], 10: [1, "1/2", "1/5"],
    11: [3, 1, "1/2", "1/6"], 12: [2, 1, "1/3", "1/7"],
    13: [4, 2, "1/2", "1/4", "1/7"]
}

@cache
def Q(n,k):
    return prod((1 << (n-i))-1 for i in range(k)) // prod((1 << (k-i))-1 for i in range(k))

@cache
def D(k):
    return prod((1 << k)-(1 << i) for i in range(k))

@cache
def factors(k,h):
    p = [1]
    for i in range(k,h):
        p = [x-(1 << i)*y for x,y in zip([0]+p,p+[0])]
    return p

def weights(r):
    d = r-1
    N = 1 << d
    for j in range(d//2+1):
        w = [0]*N
        for S in range(N//2):
            if S.bit_count()==j and not S & (S << 1):
                w[N-1-S] = 1
        for bit in range(d):
            b = 1 << bit
            for T in range(N):
                if not T & b:
                    w[T] -= w[T+b]
        normal, split = {}, {}
        for T in range(1,N):
            if not w[T]:
                continue
            R = [i+1 for i in range(d) if T >> i & 1]
            k,h = R[0],R[-1]
            inner = prod(Q(h-i,l-i) for i,l in zip(R,R[1:]))
            normal[k,h] = normal.get((k,h),0) + w[T]*inner
            if T & 2:
                tail = [i for i in R if i>=2]
                inner2 = prod(Q(h-i,l-i) for i,l in zip(tail,tail[1:]))
                split[h] = split.get(h,0) + w[T]*inner2
        yield w[0],normal,split

def gamma_polys(r):
    # Coefficient matrices in X=2^a, Y=2^b; every g_j is multiplied by D(d).
    d = r-1
    for c,normal,split in weights(r):
        P = [[0]*(d+1) for _ in range(d+1)]
        P[0][0] = c*D(d)
        for (k,h),w in normal.items():
            den = D(k)*D(h-k) << (k*(h-k))
            assert D(d)%den==0
            s = w*(D(d)//den)
            for i,v in enumerate(factors(0,h)):
                P[i][i] += s*v
            for i,v in enumerate(factors(0,k)):
                for l,z in enumerate(factors(k,h)):
                    P[i+l][l] -= s*v*z
                    P[l][i+l] -= s*v*z
        for h,w in split.items():
            den = D(h-2) << (2*(h-2))
            assert D(d)%den==0
            s = -w*(D(d)//den)
            for l,z in enumerate(factors(2,h)):
                for i in (0,1):
                    for j in (0,1):
                        P[l+i][l+j] += (-1)**(i+j)*s*z
        yield P

def poly_at(P,x,y):
    return sum(c*x**i*y**j for i,row in enumerate(P) for j,c in enumerate(row))

def translate(P,x,y):
    d = len(P)-1
    C = [[sum(comb(i,u)*x**(i-u)*P[i][j] for i in range(u,d+1))
          for j in range(d+1)] for u in range(d+1)]
    return [[sum(comb(j,v)*y**(j-v)*row[j] for j in range(v,d+1))
             for v in range(d+1)] for row in C]

for r,fs in probes.items():
    d,m = r-1,(r-1)//2
    G = list(gamma_polys(r))
    if r==5:
        assert [poly_at(P,2,16) for P in G] == [D(d)*c for c in (251,1627,601)]
        assert [poly_at(P,4,8) for P in G] == [D(d)*c for c in (446,2372,726)]
    tests = [("leading",[0]*m+[1])]
    for k,f in enumerate(map(Fraction,fs),1):
        p,q = f.numerator,f.denominator
        tests.append((str(-f),[(-1)**(m-k)*(-p)**j*q**(m-j) for j in range(m+1)]))
    tests.append(("constant",[1]+[0]*m))
    fails = []
    stats = []
    for name,ws in tests:
        P = [[sum(w*A[i][j] for w,A in zip(ws,G)) for j in range(d+1)] for i in range(d+1)]
        content = gcd(*(c for row in P for c in row))
        assert content
        P = [[c//content for c in row] for row in P]
        for a in range(1,r//2+1):
            b = r-a
            A = translate(P,1<<a,1<<b)
            vals = [c for row in A for c in row]
            neg = [(i,j) for i,row in enumerate(A) for j,c in enumerate(row) if c<0]
            if neg or A[0][0]<=0:
                fails.append((name,(a,b),len(neg),neg[:2],(A[0][0]>0)-(A[0][0]<0)))
            stats.append((min(vals),A[0][0],sum(c>0 for c in vals)))
    print("r",r,"shifted polynomials",len(stats),"failures",len(fails),
          "min coeff",min(x[0] for x in stats),
          "min constant",min(x[1] for x in stats),
          "positive coefficients",sum(x[2] for x in stats),
          "first failures",fails[:8],flush=True)
```
