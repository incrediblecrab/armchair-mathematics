```python
from fractions import Fraction
from functools import lru_cache
from math import comb
from random import Random
from time import monotonic

# Convert the ordered-pair slope contraction into a sufficient sign test
# for ALL e,h >= 2.  Write y=1-x and T(binomial(u,i))(x)=(-x)^i.
# If V(f)=[t] sum_{u<t} f(u), then
# V(binomial(u,i)*binomial(u,j))=(-1)^(i+j) * Beta(i+1,j+1).
# This follows by extracting coefficients from
# log((1+X)(1+Y))/((1+X)(1+Y)-1). Thus V(fg)=int T(f)(x)T(g)(y) dx.
# An exclusive prefix sum corresponds under T to multiplication by -x.
# Consequently the antisymmetric two-row term acquires the factor x-y.

def core_vector(L,M):
    r,k = len(L),len(M)
    g = [0]*r
    for i in range(r-2,-1,-1):
        if i<k:
            g[i+1] = -sum(comb(L[j]-M[i]+j-i-1,j-i-1)*g[j]
                          for j in range(i+2,r) if L[j]>=M[i])
        else:
            g[i+1] = (-1)**(i-k)-sum(comb(L[j]+j-i-2,j-i-1)*g[j]
                                     for j in range(i+2,r))
    return g

@lru_cache(maxsize=4096)
def transform(D,m,shift):
    # T(binomial(u+m+shift,m))(y), homogenized to degree D in x,y.
    # Return coefficients indexed by the exponent of y.
    if shift<=0:
        terms = [(-shift,(-1)**(-shift))]
    else:
        terms = [(v,comb(m+shift,m-v)*comb(shift+v-1,v)) for v in range(m+1)]
    lift = [comb(D-m,i) for i in range(D-m+1)]
    out = [0]*(D+1)
    for v,z in terms:
        for i,c in enumerate(lift,v):
            out[i] += z*c
    return tuple(out)

def kernels(L,M):
    b,k = L[0],len(M)
    g = core_vector(L,M)
    tail = [0]*b
    for j in range(2,len(L)):
        if g[j]:
            v = transform(b-1,L[j]-1,j-k)
            tail = [a+g[j]*c for a,c in zip(tail,v,strict=True)]
    A = [comb(b,i)+(tail[i] if i<b else 0)-(tail[i-1] if i else 0)
         for i in range(b+1)]
    C = (-1)**(k-1)*g[1]
    B = A.copy()
    B[k-1] += C
    B[k] -= C
    # The full slope is the integral with weight x^(h+k)y^(b+e-1-k)
    # of (1-R)*A + R*B, where R=x^(e-2)*(1-y^(h+1)) lies in (0,1).
    return A,B,C

def beta(a,b):
    return Fraction(1,(a+b+1)*comb(a+b,a))

def moment(L,M,e,h):
    b,k = L[0],len(M)
    A,B,C = kernels(L,M)
    I,J = h+k,b+e-1-k
    v = sum((a*beta(I+b-i,J+i) for i,a in enumerate(A) if a),Fraction())
    X,Y = I+b-k+e-2,J+k-1
    def anti(i,j):
        return beta(i+1,j)-beta(i,j+1)
    return v + C*(anti(X,Y)-anti(X,Y+h+1))

refs = [
    ((5,4,2,1),(2,),2,2,Fraction(8663,6126120)),
    ((9,8,7,5,4,2,1),(7,5,3,2),16,16,
      Fraction(6609573346212270871,37655409351541001832379379611800)),
    ((23,22,21,19,18,17,16,15,14,13,12,11,10,9,7,6,5,4,3,2,1),
      (18,13,8),23,2,Fraction(8677915682414927912,352535723577966310045904479914675)),
    ((28,27,26,19,18,17,16,15,14,13,12,11,10,9,7,6,5,3),
      (26,21,19,15,14,10,9,8,7,6,5,4,3,2,1),2,96,
      Fraction(92507923517047091,14278287152530801839511895058892656000)),
]
for L,M,e,h,expected in refs:
    z=moment(L,M,e,h)
    print("full chain vs beta moment",L[0],(e,h),z,z==expected,flush=True)
    assert z==expected

def admissible(L,M):
    return (0<len(M)<=len(L)-2 and
            all(L[i]>m and L[i+1]>=m for i,m in enumerate(M)))

class Stats:
    def __init__(self):
        self.n=self.good=self.badA=self.badB=self.pnegative=0
        self.examples=[]
    def add(self,L,M):
        A,B,C = kernels(L,M)
        self.n+=1
        self.badA += min(A)<0
        self.badB += min(B)<0
        if min(A+B)>=0 and max(A+B)>0:
            self.good+=1
            return
        if len(self.examples)<3:
            self.examples.append((L,M,A,B))
        # A is the interior limit when the two arms tend to infinity
        # at a fixed positive length ratio. A negative A(p) matters,
        # whereas a negative homogeneous coefficient alone does not.
        for u in range(1,16):
            val=sum(c*u**(len(A)-1-i)*(16-u)**i for i,c in enumerate(A))
            if val<0:
                self.pnegative+=1
                print("NEGATIVE LIMIT",L,M,"x",Fraction(u,16),
                      "A(x)",Fraction(val,16**(len(A)-1)),flush=True)
                for scale in (4,16,64,256):
                    h,e=scale*u,scale*(16-u)
                    z=moment(L,M,e,h)
                    if z<0:
                        print("FINITE CANDIDATE",L,M,e,h,z,flush=True)
                        raise SystemExit
                break
    def summary(self,tag):
        print(tag,"cores",self.n,"all-length certified",self.good,
              "negative A basis",self.badA,"negative B basis",self.badB,
              "negative limit at tested interior points",self.pnegative,flush=True)
        for L,M,A,B in self.examples[:1]:
            print("first inconclusive",L,M,A,B,flush=True)

start=monotonic()
ex=Stats()
for b in range(4,11):
    parts=[tuple(i for i in range(b-2,0,-1) if m>>(i-1)&1)
           for m in range(1<<(b-2))]
    for tail in parts:
        L=(b,b-1)+tail
        for M in parts:
            if admissible(L,M):
                ex.add(L,M)
ex.summary("exhaustive width<=10, nonempty inner, >=2 diagonal cells")

rng=Random(2611710)
wide=Stats()
seen=set()
while len(seen)<3500 and monotonic()-start<180:
    b=rng.randint(15,100)
    r=rng.randint(6,min(b,45))
    k=rng.randint(1,r-2)
    L=(b,b-1)+tuple(sorted(rng.sample(range(1,b-1),r-2),reverse=True))
    M=[]
    for i in range(k):
        hi=min(L[i+1],M[-1]-1 if i else b-2)
        lo=k-i
        if rng.randrange(3)==0:
            lo=max(lo,hi-rng.randint(0,3))
        M.append(rng.randint(lo,hi))
    M=tuple(M)
    if (L,M) not in seen:
        seen.add((L,M))
        assert admissible(L,M)
        wide.add(L,M)
wide.summary("sample width 15..100")
print("seconds",round(monotonic()-start,1),flush=True)
```
