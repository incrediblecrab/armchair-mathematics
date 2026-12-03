```python
from math import comb, lcm
from fractions import Fraction as F
from collections import Counter
from itertools import product

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def globalscores(n):
    rows = []
    for k in range(n+1):
        z=n-2*k
        row=[]
        for j in range(3):
            a=n-2*j
            t=F(z,a)
            for i in range(3):
                if i!=j:
                    b=n-2*i
                    t*=F(z*z-b*b,a*a-b*b)
            row.append(t)
        v=[C(n,k)*(1-sum(row))/2]+[C(n,k)*t/C(n,j) for j,t in enumerate(row)]
        d=lcm(*(x.denominator for x in v))
        rows.append((d,*[int(d*x) for x in v]))
    for h in product(*(range(C(n,k)+1) for k in range(3))):
        H=[]
        for k,(d,A,B,D,E) in enumerate(rows):
            num=A+B*h[0]+D*h[1]+E*h[2]
            if num%d or not 0<=num<=d*C(n,k): break
            H.append(num//d)
        if len(H)!=n+1: continue
        s=F(sum((n-2*k)*(C(n,k)-2*v) for k,v in enumerate(H)),2**n)
        if s>=F(9,4) and (16*s).denominator==1: yield tuple(H),s

def coordinate(n,H):
    m=n-1
    W=[[int(t==k) for t in range(6)] if k<=5 else
       [(-1)**(5-t)*C(m-t,k-t)*C(k-t-1,5-t) for t in range(6)] for k in range(m+1)]
    a,b=W[m][4:]; c,d=W[m-1][4:]; det=a*d-b*c
    assert det
    R=lambda k:range(max(0,H[k]-C(m,k-1)),min(H[k],C(m,k))+1)
    Q=[]
    for q1,q2,q3 in product(R(1),R(2),R(3)):
        u=[H[0],q1,q2,q3]
        r=q1+1-H[1]-sum(x*y for x,y in zip(u,W[m]))
        s=q2+m-H[2]-sum(x*y for x,y in zip(u,W[m-1]))
        A=r*d-b*s; B=a*s-r*c
        if A%det or B%det: continue
        u.extend((A//det,B//det))
        if u[4] not in R(4) or u[5] not in R(5): continue
        q=u+[sum(x*y for x,y in zip(u,w)) for w in W[6:]]
        if any(not 0<=v<=C(m,k) for k,v in enumerate(q)): continue
        # Both endpoints are included, using q[n]=0 (there are m=n-1 free bits).
        if any(H[k]!=(q+[0])[k]+C(m,k-1)-(q+[0])[n-k] for k in range(n+1)): continue
        a16=F(16*(2**m-2*sum(q)),2**m)
        if a16.denominator!=1: continue
        Q.append(tuple(H[k]-q[k] for k in range(1,6))+(int(a16),))
    return Q

def test(n,H,Q):
    groups=[([q for q in Q if q[0]==t],h) for t,h in [(1,H[1]),(0,n-H[1])] if h]
    if any(not U for U,h in groups): return "empty coordinate type"
    for j in range(1,5):
        lo=sum(h*min(q[j] for q in U) for U,h in groups)
        hi=sum(h*max(q[j] for q in U) for U,h in groups)
        target=(j+1)*H[j+1]
        if not lo<=target<=hi: return f"layer {j+1} needs {target}, range [{lo},{hi}]"
    T2,T3=2*H[2],3*H[3]
    mask=(1<<(T3+1))-1
    dp=[1]+[0]*T2
    for U,h in groups:
        shifts={(q[1],q[2]) for q in U}
        for _ in range(h):
            nxt=[0]*(T2+1)
            for a,x in enumerate(dp):
                if x:
                    for b,c in shifts:
                        if a+b<=T2: nxt[a+b]|=(x<<c)&mask
            dp=nxt
    return "survives" if dp[T2]>>T3 else "joint incidence obstruction"

for n in (12,13,14):
    G=list(globalscores(n))
    print("n",n,"global candidates by score",sorted(Counter(s for H,s in G).items()))
    tally=Counter()
    for H,s in G:
        Q=coordinate(n,H)
        result=test(n,H,Q)
        tally[result.split()[0]]+=1
        if n==12 or H[:7]==(0,3,12,10,10,171,624) or result=="survives":
            print("  ",H[:n//2+1],s,len(Q),result)
            if n==12: print("    incidence vectors incl. 16*a_i:",Q)
    print("  outcomes",dict(tally))
```
