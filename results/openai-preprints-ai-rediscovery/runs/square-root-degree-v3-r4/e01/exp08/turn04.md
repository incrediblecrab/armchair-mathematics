```python
from math import comb
from fractions import Fraction as Q
from collections import Counter

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
B=(0,1,-12,59,-87,40)
L=(22,36,-32,-60,26,40)  # 32 B((1+z)/2)
def energy(a,m):
    q,r=divmod(abs(a),m)
    return (m-r)*q*q+r*(q+1)**2

# Split on the unique accepted singleton i. D=B_{i=1}-B_{i=0}
# has D(0)=1, D(1)=e in {0,1}. Its initial derivative l counts
# rejected pairs containing i with a minus sign. B_{i=0}=B-pD
# starts with (-12-l)p^2, so l <= -12.
m=43
hist=Counter()
pool=[]
for l in range(-m,-11):
    for e in range(2):
        for r in range(-2*m,2*m+1):
            # In 16 D((1+z)/2)=sum_j h_j z^j, the values and first
            # derivatives at +-1 give four equations. h0 is free.
            for h0 in range(-16,17):
                even=8*(1+e)-h0
                odd=8*(e-1)
                h3=2*(r+l)-odd//2
                h1=odd-h3
                h4=2*(r-l)-even
                h2=even-h4
                h=(h0,h1,h2,h3,h4)
                # h_j is the sum of the uniform integer spectrum
                # over all level j+1 sets containing i.
                E=sum(energy(v,C(m,j))+energy(L[j+1]-v,C(m,j+1))
                      for j,v in enumerate(h))
                if E>220: continue
                # D(p)=sum d_j p^j
                v=[sum(h[k]*C(k,j)*2**j*(-1)**(k-j) for k in range(j,5)) for j in range(5)]
                if any(z%16 for z in v): continue
                d=tuple(z//16 for z in v)
                assert d[0]==1 and d[1]==l and sum(d)==e and sum(j*x for j,x in enumerate(d))==r
                pool.append((h,d))
print("after split uniform energy at n=44:",len(pool))

def accept_counts(co,n):
    return [sum(z*C(n-i,j-i) for i,z in enumerate(co)) for j in range(n+1)]
def derivatives(co,p):
    return [sum(co[j]*C(j,k)*p**(j-k) for j in range(k,len(co))) for k in range(len(co))]
def filters(h,d,n):
    m=n-1
    co0=[x-y for x,y in zip(B,(0,)+d)]
    co1=[x+y for x,y in zip(co0,d+(0,))]
    if any(not 0<=v<=C(m,j) for co in (co0,co1) for j,v in enumerate(accept_counts(co,m))):
        return "layers"
    for p in (Q(1,2),Q(1,4),Q(3,4),Q(1,3),Q(2,3),Q(1,5),Q(4,5),Q(3,8)):
        s=p.denominator
        u,v=derivatives(B,p),derivatives(d,p)
        w=[0]
        for k in range(1,6):
            scale=s**(5-k)
            t=(u[k]-v[k-1])*scale
            z=v[k-1]*scale
            assert z.denominator==t.denominator==1
            w.append((p*(1-p))**k*(energy(z.numerator,C(m,k-1))+energy(t.numerator,C(m,k)))/scale**2)
        slack=u[0]*(1-u[0])-sum(w)
        if slack<0: return "split Parseval"
        for k in range(1,6):
            mom=sum(C(j,k)*w[j] for j in range(k,6))+C(5,k)*slack
            if mom<(p*(1-p))**k*(abs(v[k-1])+abs(u[k]-v[k-1])):
                return "split moment"
        for co in (co0,co1):
            u1=derivatives(co,p)
            w1=[0]+[(p*(1-p))**k*energy(int(u1[k]*s**(5-k)),C(m,k))/s**(2*(5-k)) for k in range(1,6)]
            rem=u1[0]*(1-u1[0])-sum(w1)
            if rem<0: return "restriction Parseval"
            for k in range(1,6):
                if sum(C(j,k)*w1[j] for j in range(k,6))+C(5,k)*rem<(p*(1-p))**k*abs(u1[k]):
                    return "restriction moment"
    return "survives"
left=[]
for h,d in pool:
    status=filters(h,d,44)
    hist[status]+=1
    if status=="survives": left.append(d)
print("at largest allowed relevant dimension (pad smaller gates):",hist)
print("first survivors:",left[:12])
```
