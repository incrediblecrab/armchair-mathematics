```python
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, lcm, comb
import sympy as sp

class Rational:
    scalar = staticmethod(Q)
    add = staticmethod(lambda a,b: a+b)
    neg = staticmethod(lambda a: -a)
    mul = staticmethod(lambda a,b: a*b)
    inv = staticmethod(lambda a: 1/Q(a))

class Finite:
    def __init__(self, p, f):
        self.p = p
        d = len(f)-1
        self.q = q = p**d
        digits = [tuple((a//p**i)%p for i in range(d)) for a in range(q)]
        def enc(v):
            return sum((x%p)*p**i for i,x in enumerate(v))
        plus = [[enc([x+y for x,y in zip(u,v)]) for v in digits] for u in digits]
        minus = [enc([-x for x in u]) for u in digits]
        times = []
        for u in digits:
            row = []
            for v in digits:
                a = [0]*(2*d-1)
                for i,x in enumerate(u):
                    for j,y in enumerate(v):
                        a[i+j] += x*y
                for j in range(len(a)-1,d-1,-1):
                    for i in range(d):
                        a[j-d+i] -= a[j]*f[i]
                row.append(enc(a[:d]))
            times.append(row)
        inverse = [None]+[t.index(1) for t in times[1:]]
        self.add = lambda a,b: plus[a][b]
        self.neg = lambda a: minus[a]
        self.mul = lambda a,b: times[a][b]
        self.inv = lambda a: inverse[a]
    def scalar(self,x):
        return x%self.p

def seed(K,b):
    ad,ng,mu,iv,S = K.add,K.neg,K.mul,K.inv,K.scalar
    h,t = ad(b,1),ad(b,S(2))
    if not b or not h or not t:
        return
    def trim(v):
        while v and not v[-1]:
            v.pop()
        return v
    def plus(v,x,w,j=0):
        v = list(v)+[0]*max(0,len(w)+j-len(v))
        for i,y in enumerate(w,j):
            v[i] = ad(v[i],mu(x,y))
        return trim(v)
    def times(v,w):
        out = []
        for i,x in enumerate(v):
            out = plus(out,x,w,i)
        return out
    def val(v,i):
        return v[i] if i<len(v) else 0
    T = [S(comb(5,i)) for i in range(6)]
    s = [1]
    for j in range(1,5):
        e = times([1,1],times(s,plus([mu(b,x) for x in T],ng(h),s)))
        s.append(mu(val(e,j),iv(t)))
    c = []
    for i,x in enumerate(s):
        c = plus(c,x,[S(comb(i,j)*(-1)**(i-j)) for j in range(i+1)])
    A = [mu(x,S((-1)**i)) for i,x in enumerate(T)]
    B = plus([0]*5+[b],ng(h),c)
    F = plus([1],1,times(B,c),1)
    D = [0]*max(0,len(F)-5)
    while len(F)>=6:
        j = len(F)-6
        D[j] = mu(F[-1],iv(A[-1]))
        F = plus(F,ng(D[j]),A,j)
    assert not F
    C,w = c,[]
    for j in range(11,0,-1):
        if (len(A),len(B)) != (j//2+1,(j+1)//2):
            return
        if j%2:
            x = mu(B[-1],iv(A[-1]))
            B,D = plus(B,ng(x),A),plus(D,ng(x),C,1)
        else:
            x = mu(A[-1],iv(B[-1]))
            A,C = plus(A,ng(x),B,1),plus(C,ng(x),D)
        w.append(x)
    assert (A,B,C,D)==([1],[],[],[1])
    w.reverse()
    return w+[mu(x,h if i%2 else iv(h)) for i,x in enumerate(w)]

def replay(K,w,k):
    ad,ng,mu = K.add,K.neg,K.mul
    L,R = [0]*(k+1),[0]*(k+1)
    seen = set()
    assert len(w)==22 and all(w)
    for j,x in enumerate(w):
        V,U = (R,L) if j%2 else (L,R)
        V[0] = ad(V[0],x)
        for i in range(2,k+1):
            rhs = mu(R[0],L[i-2]) if i%4>=2 else mu(L[0],R[i-2])
            V[i] = ad(rhs,ng(U[i]))
            if i==2 and j%2==0:
                L[1] = L[2]
        assert L[1]==L[2] and R[1]==0
        assert all(ad(L[i],R[i])==(mu(R[0],L[i-2]) if i%4>=2 else mu(L[0],R[i-2]))
                   for i in range(2,k+1))
        seen.add((j%2,tuple(V)))
    assert not any(L+R) and len(seen)==22
    return len(seen)

K = Rational()
pool = {}
for b in sorted({Q(a,d) for a in range(-12,13) for d in range(1,5)},
                key=lambda x:(abs(x.numerator)+x.denominator,x.denominator,x)):
    w = seed(K,b)
    if w:
        bad = lcm(*(abs(x.numerator)*x.denominator for x in w+[b,b+1,b+2]))
        pool[b] = (bad,w)

def exceptional(g):
    for p in (2,3,7):
        while not g%p:
            g//=p
    return g==1

def score(bs):
    return (sum(b.denominator!=1 for b in bs),sum(abs(b.numerator)+b.denominator for b in bs))
for nseed in (1,2,3,4):
    candidates = [bs for bs in combinations(pool,nseed) if exceptional(gcd(*(pool[b][0] for b in bs)))]
    if not candidates:
        continue
    bs = min(candidates,key=score)
    print("rational parameter set",tuple(map(str,bs)),
          "prime support of gcd",sp.factorint(gcd(*(pool[b][0] for b in bs))))
    for b in bs:
        bad,w = pool[b]
        print("b",b,"bad primes",sorted(sp.factorint(bad)),
              "replay distinct",tuple(replay(K,w,k) for k in (17,18)))
    break

for p,f in [(2,[1,1,1]),(2,[1,1,0,1]),(3,[1,0,1]),(2,[1,1,0,0,1]),
            (3,[1,2,0,1]),(2,[1,0,1,0,0,1])]:
    K = Finite(p,f)
    good = []
    for b in range(K.q):
        w = seed(K,b)
        if w:
            assert all(replay(K,w,k)==22 for k in (17,18))
            good.append(b)
    print("q",K.q,"admissible b count",len(good),"first",good[:1])
    if K.q in (8,9):
        word = {8:"6353251411111416335363",9:"5614466573365732582374"}[K.q]
        print("unrestricted replay",word[:11],word[11:],
              tuple(replay(K,list(map(int,word)),k) for k in (17,18)))
```
