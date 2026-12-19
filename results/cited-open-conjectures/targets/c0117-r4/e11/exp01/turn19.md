```python
from math import comb, gcd, lcm, prod, factorial
from fractions import Fraction as F
from collections import Counter, defaultdict

# Can the successful first-hit allocations be made nonnegative endpoint
# by endpoint, possibly choosing (theta,phi) separately for each (s,k)?
# This is stronger than nonnegativity after summing within a first-hit cohort.
S, K, N = 260, 37, 34
T = S+K+2
C = [[comb(n,i) for i in range(n+1)] for n in range(T+1)]
E = [[b*(b-(row[i-1] if i else 0)) for i,b in enumerate(row)] for row in C]
C = [[b*b for b in row] for row in C]
Fj = [[1]+[0]*T, [1]*(T+1)]
for j in range(1,K):
    old,cur = Fj[-2:]
    nxt = []
    for n in range(len(cur)-1):
        if n<=j+1:
            nxt.append(factorial(n))
        else:
            t = sum(e*cur[i]*cur[n+1-i] for i,e in enumerate(E[n]) if e)
            nxt.append(t-sum(C[n][i]*old[i]*nxt[n-i] for i in range(1,n+1)))
    Fj.append(nxt)
assert all(Fj[2][s]==comb(2*s,s)//(s+1) for s in range(S+3))

def parts(n,k,cap=None):
    if cap is None:
        cap=n
    if k==1:
        if 1<=n<=cap:
            yield (n,)
    else:
        for i in range((n+k-1)//k,min(cap,n-k+1)+1):
            for p in parts(n-i,k-1,i):
                yield (i,)+p

def twolevel(n,k):
    for base in sorted({1,2,3,max(1,n//(2*k)),n//k}):
        rest=n-k*base
        if rest<0:
            continue
        for t in range(1,k+1):
            a,b=divmod(rest,t)
            yield (base+a+1,)*b+(base+a,)*(t-b)+(base,)*(k-t)

def corners(poly,A,B,C):
    if not poly:
        return []
    out=[]
    for p,t in zip(poly,poly[1:]+poly[:1]):
        u=A+B*p[0]+C*p[1]
        v=A+B*t[0]+C*t[1]
        if u>=0:
            out.append(p)
        if u*v<0:
            f=u/(u-v)
            out.append(tuple(x+f*(y-x) for x,y in zip(p,t)))
    return list(dict.fromkeys(out))

square=[(F(0),F(0)),(F(1),F(0)),(F(1),F(1)),(F(0),F(1))]
def feasible(constraints):
    poly=square
    for p,A,B,C in constraints:
        poly=corners(poly,A,B,C)
        if not poly:
            return False
    return True

def dim(p):
    z=[a+len(p)-1-i for i,a in enumerate(p)]
    return factorial(sum(p))*prod(a-b for i,a in enumerate(z) for b in z[i+1:])//prod(factorial(a) for a in z)

stats=defaultdict(Counter)
first={}
checked=0
for s in list(range(2,N+1))+[50,65,80,105,140,170,220,260]:
    for k in range(2,min(s,K)+1):
        j=k-1
        H=Fj[k][s]-Fj[j][s]
        L=Fj[j][s]-Fj[j-1][s]
        g=(s+1)*Fj[k][s]-Fj[k][s+1]-H
        A=(s+1)*Fj[j][s]-Fj[j][s+1]
        q=A-L
        Y=(s+1)**2*Fj[j][s]-2*(s+1)*Fj[j][s+1]+Fj[j][s+2]-Fj[j-1][s+1]-2*A+L
        label="complete" if s<=N else "stress"
        endpoints=parts(s,k) if s<=N else sorted(set(twolevel(s,k))|
                                {mu+(1,) for mu in twolevel(s-1,j)})
        low,high=F(0),F(1)
        ok01=ok10=True
        constraints=[]
        for p in endpoints:
            checked+=1
            x=[a+k-1-i for i,a in enumerate(p)]
            G=F((s+1)*prod(x),prod(b+1 for b in x))-1
            J=D=F(0)
            if p[-1]==1:
                J=F(prod(x[:-1]),prod(b-1 for b in x[:-1]))-1
                # Last-column growth to height 2, zero if blocked.
                extra=F((s+1)*prod(b-2 for b in x[:-1]),2*prod(b-1 for b in x[:-1]))
                D=s-G-J-extra
            if s<=14:
                f=dim(p)
                assert f*G==dim(p+(1,))-f and f*J==(s*dim(p[:-1])-f if p[-1]==1 else 0)
                direct=0
                if p[-1]==1:
                    mu=p[:-1]
                    for i,b in enumerate(mu):
                        if not i or mu[i-1]>b:
                            nu=mu[:i]+(b+1,)+mu[i+1:]
                            direct+=dim(nu+(1,))-dim(nu)
                assert f*D==direct
            assert min(G,J,D)>=0
            den=lcm(G.denominator,J.denominator,D.denominator)
            g1,j1,d1=[z.numerator*(den//z.denominator) for z in (G,J,D)]
            a=den*((s+1)*L-Y)+g1*L+(2*g-L-q)*j1
            b=den*Y-H*d1
            c=2*(g1*q-g*j1)
            u,v=a+c,a+b  # scores at (0,1) and (1,0)
            ok01 &= u>=0
            ok10 &= v>=0
            if min(a,a+b,a+c,a+b+c)<0:
                scale=gcd(gcd(a,b),c) or 1
                constraints.append((p,a//scale,b//scale,c//scale))
            if u<0 or v<0:
                if u==v:
                    low,high=F(1),F(0)
                elif u<v:
                    low=max(low,F(-u,v-u))
                else:
                    high=min(high,F(u,u-v))
        if ok01 and ok10:
            key="both allocations pass pointwise"
        elif ok01 or ok10:
            key="only (0,1) passes" if ok01 else "only (1,0) passes"
        elif low<=high:
            key="only a mixture passes on theta+phi=1"
        elif feasible(constraints):
            key="requires leaving theta+phi=1"
        else:
            key="no pointwise allocation in entire square"
            if key not in first:
                witness=list(constraints)
                # Retain a small irreducible infeasible subsystem.
                i=0
                while i<len(witness):
                    reduced=witness[:i]+witness[i+1:]
                    if not feasible(reduced):
                        witness=reduced
                    else:
                        i+=1
                assert len(witness)<=3 and not feasible(witness)
                first[key]=(s,k,witness)
        stats[label][key]+=1
        if key not in first:
            first[key]=(s,k,(low,high))
print("Endpoint checks:",checked)
for mode,counts in stats.items():
    print(mode,dict(counts))
print("First cases; obstruction tuples mean a+b*theta+c*phi >= 0:")
for key,v in first.items():
    print(key,v)
```
