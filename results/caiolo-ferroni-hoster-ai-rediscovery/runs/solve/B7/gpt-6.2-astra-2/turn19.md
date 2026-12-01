```python
# Use nonuniform generic gains, not a common gain group. On r vertices take
# all coordinate vectors e_i and m_ij vectors e_i+t_a e_j per pair, with all
# t_a algebraically independent. A flat chooses zero coordinates Z and a
# forest on their complement: the latter records independent ratio equations
# between coordinates. Its restriction is M[Z] plus one coloop per forest edge.
import math, random, time
from functools import lru_cache as memo
from fractions import Fraction
import numpy as np

@memo(None)
def fib(d):
    return [(-1)**i*math.comb(d-i,i) for i in range(d//2+1)]
def inc(h,p,c,m):
    for i,x in enumerate(p):
        for j,y in enumerate(c):h[i+j]+=m*x*y

def compute(W):
    n=len(W);full=(1<<n)-1
    @memo(None)
    def sub(v):
        a=[];s=v
        while s:
            a.append(s);s=(s-1)&v
        return a+[0]
    @memo(None)
    def tree(U):
        if U.bit_count()<=1:return 1
        # Split the tree at the first edge incident to its least vertex;
        # summing over an arbitrary marked edge counts each tree |U|-1 times.
        s=0
        for A in sub(U):
            if A==U or not A&-U:continue
            B=U^A
            w=sum(W[i][j] for i in range(n) if A>>i&1 for j in range(n) if B>>j&1)
            s+=w*tree(A)*tree(B)
        return s//(U.bit_count()-1)
    @memo(None)
    def forest(U):
        if not U:return (1,)
        f=[0]*U.bit_count()
        for A in sub(U):
            if not A&-U:continue
            w=tree(A)
            if w:
                for k,v in enumerate(forest(U^A)):f[A.bit_count()-1+k]+=w*v
        return tuple(f)
    @memo(None)
    def data(U,b):
        r=U.bit_count()+b
        totals=[[0]*(k//2+1) for k in range(r)]
        for Z in sub(U):
            z=Z.bit_count()
            for k,v in enumerate(forest(U^Z)):
                if not v:continue
                for c in range(b+1):
                    j=z+k+c
                    if j>=r:continue
                    p=F(Z,k+c);w=v*math.comb(b,c)
                    for i,x in enumerate(p):totals[j][i]+=w*x
        return totals
    @memo(None)
    def F(U,b):
        r=U.bit_count()+b
        if r<2:return (1,)
        f=[0]*(r//2+1)
        for k,p in enumerate(data(U,b)):inc(f,p,fib(r-k),(-1)**(r-k+1))
        return f
    totals=data(full,0);res=[]
    for r in range(5,n+1):
        h=[0]*((r-1)//2+1)
        for k,p in enumerate(totals[:r]):inc(h,p,fib(r-k-1),(-1)**(r-k+1))
        res.append(h)
    return res
def cert(h):
    if len(h)==3:return h[1]*h[1]>=4*h[0]*h[2]
    s=Fraction(h[0]*(len(h)-1),h[1])
    lg=[math.log(c)+i*(math.log(s.numerator)-math.log(s.denominator)) for i,c in enumerate(h)]
    z=sorted(np.roots([math.exp(y-max(lg)) for y in reversed(lg)]),key=lambda a:a.real)
    ts=[s*Fraction(float((a.real+b.real)/2)) for a,b in zip(z,z[1:])]
    if any(t>=0 for t in ts) or any(a>=b for a,b in zip(ts,ts[1:])):return False
    for i,t in enumerate(ts):
        a,b=t.as_integer_ratio();v=h[-1];scale=1
        for x in reversed(h[:-1]):
            scale*=b;v=v*a+x*scale
        if (-1)**(len(h)-2-i)*v<=0:return False
    return True
random.seed(93071)
t0=time.monotonic();done=0
for it in range(1000):
    n=random.choice([6,7,8,8,9])
    W=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i):
            W[i][j]=W[j][i]=random.choice([0,0,0,1,1,2,7,100,10**5,10**12])
    for r,h in enumerate(compute(W),5):
        if not cert(h):
            import sympy as sp
            P=sp.Poly.from_list(h[::-1],sp.Symbol('t'))
            count=sum(m for _,m in P.intervals())
            if count<P.degree():
                print("FOUND: weights, truncation rank, gamma",W,r,h,flush=True)
                quit()
        done+=1
    if time.monotonic()-t0>235:break
print("exactly certified",done,"generic frame matroids or truncations")
```
