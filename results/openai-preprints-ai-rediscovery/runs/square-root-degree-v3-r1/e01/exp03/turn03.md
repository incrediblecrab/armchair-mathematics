```python
from math import comb
from fractions import Fraction as F
from collections import Counter
from itertools import product

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def globals12():
    n=12
    # Mean sign at Hamming weight k is z times a quadratic in z^2, z=n-2k.
    B=[]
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
        B.append(row)
    for h in product(*(range(C(n,k)+1) for k in range(3))):
        y=[1-F(2*h[j],C(n,j)) for j in range(3)]
        H=[C(n,k)*(1-sum(t*v for t,v in zip(row,y)))/2 for k,row in enumerate(B)]
        if any(v.denominator!=1 or not 0<=v<=C(n,k) for k,v in enumerate(H)):
            continue
        H=tuple(map(int,H))
        score=F(sum((n-2*k)*(C(n,k)-2*v) for k,v in enumerate(H)),2**n)
        if score>=F(9,4) and (16*score).denominator==1:
            yield H,score

def profiles(n,H):
    m=n-1
    W=[[int(t==k) for t in range(6)] if k<=5 else
       [(-1)**(5-t)*C(m-t,k-t)*C(k-t-1,5-t) for t in range(6)] for k in range(m+1)]
    a,b=W[n-1][4:]; c,d=W[n-2][4:]
    det=a*d-b*c
    assert det
    Q=[]
    R=lambda k:range(max(0,H[k]-C(m,k-1)),min(H[k],C(m,k))+1)
    for q1,q2,q3 in product(R(1),R(2),R(3)):
        u=[H[0],q1,q2,q3]
        r=q1+C(m,0)-H[1]-sum(x*y for x,y in zip(u,W[n-1]))
        s=q2+C(m,1)-H[2]-sum(x*y for x,y in zip(u,W[n-2]))
        A=r*d-b*s; B=a*s-r*c
        if A%det or B%det: continue
        u.extend((A//det,B//det))
        if u[4] not in R(4) or u[5] not in R(5): continue
        q=u+[sum(x*y for x,y in zip(u,w)) for w in W[6:]]
        if any(not 0<=v<=C(m,k) for k,v in enumerate(q)): continue
        if any(H[k]!=q[k]+C(m,k-1)-q[n-k] for k in range(1,n+1)): continue
        Q.append(tuple(H[k]-q[k] for k in range(1,6)))
    return Q

def feasible_inc(n,H,Q):
    # Incidence counts at layers 1,2,3 determine the whole restricted profile.
    T2,T3=2*H[2],3*H[3]
    dp={(0,0)}
    for j in range(n):
        U={(v[1],v[2]) for v in Q if v[0]==int(j<H[1])}
        dp={(a+x,b+y) for a,b in dp for x,y in U if a+x<=T2 and b+y<=T3}
        if not dp: return False
    return (T2,T3) in dp

G=list(globals12())
print("Global 12-bit profiles by score:",sorted(Counter(s for H,s in G).items()))
surv=[]
for H,s in G:
    Q=profiles(12,H)
    ok=feasible_inc(12,H,Q)
    if ok: surv.append((H[:7],s,len(Q)))
    if H[:7]==(0,3,9,1,9,162,462): print("Specified 12 profile:",s,Q,ok)
print("surviving 12 profiles:",len(surv))
for row in surv[:100]: print(row)

h=(0,3,12,10,10,171,624)
H=h+tuple(C(13,k)-h[13-k] for k in range(7,14))
Q=profiles(13,H)
print("Specified 13 profile:",len(Q),"aggregate feasibility:",feasible_inc(13,H,Q))
```

