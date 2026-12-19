```python
from collections import Counter
from fractions import Fraction
import numpy as np
from sympy import divisors, factorint

def mul(a,b,f,q):
    s = 0
    while b:
        if b&1: s ^= a
        b >>= 1
        a <<= 1
        if a&q: a ^= f
    return s

def pw(a,e,f,q):
    y = 1
    while e:
        if e&1: y = mul(y,a,f,q)
        a = mul(a,a,f,q)
        e >>= 1
    return y

def field(m):
    q = 1<<m
    M = q-1
    primes = tuple(factorint(M))
    f = next(f for f in range(q+1, 2*q, 2) if pw(2,M,f,q)==1
             and all(pw(2,M//p,f,q)!=1 for p in primes))
    P = np.empty(q,dtype=np.int32)
    P[0] = 1
    for s in range(m):
        length = 1<<s
        a = pw(2,length,f,q)
        T = [np.array([mul(a,j<<shift,f,q) for j in range(256)],dtype=np.int32)
             for shift in range(0,m,8)]
        for start in range(0,length,1<<17):
            v = P[start:min(start+(1<<17),length)]
            w = P[length+start:length+start+len(v)]
            w[:] = T[0][v&255]
            for j in range(1,len(T)):
                w ^= T[j][(v>>(8*j))&255]
    assert P[M]==1
    P = P[:M]
    log = np.empty(q,dtype=np.int32)
    for start in range(0,M,1<<18):
        end = min(start+(1<<18),M)
        log[P[start:end]] = np.arange(start,end,dtype=np.int32)
    log[0] = M
    return f,P,log

def scan(m,f,P,log,n):
    M = len(P)
    t = M//n
    H = P[::t]
    # For every x in nonzero coset C, the number of ordered representations
    # x=h+h' is exactly |{s in H : 1+s in C}|, by scaling by h.
    hist = np.zeros(t,dtype=np.int64)
    for start in range(1,n,1<<17):
        labels = log[1^H[start:start+(1<<17)]] % t
        hist += np.bincount(labels,minlength=t)
        if np.all(hist):
            return "diameter <= 3"
    vals = hist[hist>0]
    if vals.min()!=vals.max():
        return "non-DR shell 2"

    cell = log % t
    cell[0] = t
    rep = np.append(P[:t],np.int32(0))
    D = np.full((2,t+1),-1,dtype=np.int16)
    D[0,t] = 0
    front = np.array([t],dtype=np.int32)
    sizes, c = [], []
    while front.size:
        i = len(sizes)
        other = D[(i+1)%2]
        sizes.append(len(front)*n-(n-1)*int(np.any(front==t)))
        reached = np.zeros(t+1,dtype=bool)
        uniform = None
        width = min(n,1<<17)
        rows = (1<<17)//width
        for start in range(0,len(front),rows):
            xs = rep[front[start:start+rows]]
            back = np.zeros(len(xs),dtype=np.int64)
            for h0 in range(0,n,width):
                dst = cell[xs[:,None]^H[h0:h0+width]]
                reached[dst.ravel()] = True
                if i: back += np.count_nonzero(other[dst]==i-1,axis=1)
            if uniform is None: uniform = int(back[0])
            if not np.all(back==uniform):
                return "non-DR shell "+str(i)
        c.append(uniform)
        front = np.flatnonzero(reached & (other<0))
        other[front] = i+1
        if i==2 and np.all(other>=0):
            return "diameter <= 4"
    assert sum(sizes)==2*(M+1)
    d = len(c)-1
    if d<5: return "diameter <= 4"

    weights = (P.reshape(n,t)&1).sum(axis=0,dtype=np.int64)
    theta = int(np.abs(n-2*weights).max())
    u = [Fraction(1),Fraction(theta,n)]
    for i in range(1,d):
        u.append((theta*u[i]-c[i]*u[i-1])/(n-c[i]))
    assert theta*u[-1]==c[-1]*u[-2] and all(x>y for x,y in zip(u,u[1:]))
    R = {i:i*i*(1-u[1])/(1-u[i]) for i in range(d//2+1,d+1)}
    best = max(range(d//2+1,d-1),key=R.get)
    print("DR",m,n,hex(f),"d,theta",d,theta,"shells",sizes,"c",c,
          "best interior, score, endpoint scores",best,str(R[best]),str(R[d-1]),str(R[d]),
          flush=True)
    if R[best]>max(R[d-1],R[d]):
        print("COUNTEREXAMPLE",m,n,hex(f),best,"u",list(map(str,u)),"margins",
              [str(best**2*(1-u[j])-j*j*(1-u[best])) for j in (d-1,d)],flush=True)
    return "DR, diameter >= 5"

def run(m):
    f,P,log = field(m)
    ns = [int(n) for n in divisors(len(P)) if n>1 and
          all(pow(2,m//p,int(n))!=1 for p in factorint(m))]
    summary = Counter(scan(m,f,P,log,n) for n in ns)
    print("m =",m,"poly =",hex(f),"parameters =",len(ns),"outcomes =",dict(summary),flush=True)
    return summary

total = Counter()
for m in range(19,25):
    total.update(run(m))
print("Exhaustive ord_n(2) from 19 to 24:",sum(total.values()),dict(total))
```
