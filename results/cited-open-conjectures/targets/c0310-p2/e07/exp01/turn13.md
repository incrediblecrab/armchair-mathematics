```python
from fractions import Fraction as F
from math import comb
from functools import cache

# Quantify the quartic certificate: try to bound 24*c4/(c0*D^4)
# uniformly away from zero. All shifts, minima and tail bounds are rational.
H = 1024
ij = [(i,k-i) for k in range(1,5) for i in range(1,k+1)]
splits = {(i,j): [(a,b,i-a,j-b) for a,b in ij if a<i and b<=j] for i,j in ij}
prev, cur = {}, {(1,0): F(1)}
sums = [F(0)]*5
slopes = [None]*5
rows = []
seed = {k:F(0) for k in (2,3,4)}
small_groups = {}
worst = {}
qset = [F(i,48) for i in range(13)]

def path_poly(R,q):
    b = [0,0]+[sums[k]-R[k]*sums[1] for k in (2,3,4)]
    d = 12-24*q
    return [24*b[4],24*(b[3]+R[4]),d*b[2]+24*R[3],d*R[2],1-12*q*q]

def floor_multiple(x,n):
    return (n*x.numerator)//x.denominator

def ceil_multiple(x,n):
    return -floor_multiple(-x,n)

for h in range(1,H+2):
    s = (h+1)//2
    B = {u:cur.get(u,F(0))/s for u in ij}
    L = {}
    for i,j in ij:
        L[i,j] = B[i,j]-sum(((a+b)*L[a,b]*B[c,d]
                              for a,b,c,d in splits[i,j]), F(0))/(i+j)
    ell = [F(0)]+[sum(L[i,k-i] for i in range(1,k+1)) for k in range(1,5)]
    if h>=H:
        for k in seed:
            seed[k] = max(seed[k],sum(abs(cur.get((i,k-i),0))
                                      for i in range(1,k+1))/F(h**k))
    if h<=H:
        for k in range(1,5):
            sums[k] += ell[k]
        row = [F(0),F(1)]+[ell[k]/ell[1] for k in (2,3,4)]
        for k in (2,3,4):
            slopes[k] = row[k] if slopes[k] is None else min(slopes[k],row[k])
        A0 = sums[1]+max(0,8-h)
        # Each normalized shifted coefficient bounds the same ratio:
        # if c(A0+y) >= eps*(A0+y)^4 coefficientwise, it does so on y>=0.
        wt = [[F(comb(k,j),comb(4,j))/A0**(4-k) for k in range(j,5)]
              for j in range(5)]
        def margin(R,q):
            p = path_poly(R,q)
            return min((sum(a*b for a,b in zip(w,p[j:])),j)
                       for j,w in enumerate(wt))
        if h<=40:
            rows.append(row)
            choices = []
            for q in qset:
                v,j,i = min((*margin(R,q),i) for i,R in enumerate(rows,1))
                choices.append((v,q,j,i))
            v,q,j,i = max(choices)
            small_groups.setdefault(q,[]).append(h)
            label = "correlated, h<=40"
        else:
            v,j = margin(slopes,F(0))
            q,i = F(0),0
            label = "independent slopes, 41<=h<=1024"
        item = v,h,q,j,i
        if label not in worst or item<worst[label]:
            worst[label] = item
    nxt = {(i,j):prev.get((i,j),0)+int((i,j)==(1,0))+i*L[i,j]
           +(i-1)*L.get((i-1,j),0)-i*L.get((i,j-1),0) for i,j in ij}
    prev,cur = cur,nxt

for label,(v,h,q,j,i) in worst.items():
    print(label,"lower margin (floor in millionths), h,q,shift degree,optional height",
          floor_multiple(v,10**6),h,q,j,i,flush=True)
    if h<=40:
        print("exact small-height bottleneck",v,flush=True)
print("maximizing tangents q: heights", {str(q):v for q,v in small_groups.items()},flush=True)
print("upper seeds ceil(1000*X[h,k]/h^k), h=1024,1025",
      {k:ceil_multiple(v,1000) for k,v in seed.items()},flush=True)

# Recheck the infinite induction using only the rounded-up seeds.
@cache
def S(a,b):
    x=F(1,2**a)
    m=[1/(1-x)]
    for k in range(1,b+1):
        m.append(x/(1-x)*sum(comb(k,j)*m[j] for j in range(k)))
    return sum(comb(b,j)*9**(b-j)*m[j] for j in range(b+1))/H**a

force={2:S(1,2)+2*S(1,1),
       3:3*(3*S(1,1)+4*S(1,0))+S(2,3)+2*S(2,2),
       4:16*S(1,1)+42*S(1,0)+3*(4*S(2,2)+6*S(2,1))+S(3,4)+2*S(3,3)}
C={2:3,3:4,4:6}
for k in C:
    check=2*(F(ceil_multiple(seed[k],1000),1000)+force[k])
    assert check<C[k]
    print("order",k,"exact normalized tail upper bound from rounded seeds",check,flush=True)

a=F(15,2)
clog={2:F(7,2),3:F(5),4:F(8)}
tail=1-sum((12 if k==2 else 24)*clog[k]*(k-1)**(k-1)/
           (k**k*a*(a*(1-F(1,k)-F(1,H))-1)**(k-1)) for k in clog)
v=min(tail,*(item[0] for item in worst.values()))
assert v>0
den=next(n for n in range(1,100000) if F(1,n)<=v)
print("uniform consequence for every D>=8: 24*c4 >=",F(1,den),
      "* D^4 * c0; tail margin",tail,flush=True)
```
