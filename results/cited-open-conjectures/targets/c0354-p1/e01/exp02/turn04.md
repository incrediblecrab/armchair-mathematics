```python
from math import comb
from functools import cache
from fractions import Fraction
from collections import Counter

@cache
def H(m,d):
    if d < 0:
        return 0
    j = d & 1
    return (1 << j)*sum(comb(m-j,h) for h in range(min(m-j,d//2)+1))

@cache
def B(n,p,q):
    return max(H(m,m-p)*H(n-m,n-m-q) for m in range(p,n-q+1))

# Check the two ingredients of a rank-pair upper bound, independently
# of the DP. Reciprocal convexity is tested without any division.
for m in range(1,151):
    for d in range(2*m+2):
        l,z,h = H(m,d-1),H(m,d),H(m,d+1)
        assert 2*l*h <= z*(l+h)
    for s in range(m):
        prev = 2*H(m,s)
        for x in range(1,2*m+1):
            v = H(m,s-x)+H(m,s+x)
            assert v >= prev
            prev = v

# At mirrored ranks with maximum offset d, let l,h be the two
# normalized fibre sizes on a side (normalized by its offset-zero
# size), M=(h+l)/2, T=(h-l)/2. Reciprocal convexity gives
# T^2 >= M(M-1). Consequently M1*M2-T1*T2 <= max(M1,M2).
# The maximum M on each side occurs at offset d. Thus the per-pair
# score is no larger than awarding this pair's entire offset to one
# side. Allow the winning side to differ at every reflected pair.
@cache
def side(a,p,d):
    return H(a,a-p-d)+H(a,a-p+d)

def envelope(p,q,a,c,b):
    A,V = H(a,a-p),H(b,b-q)
    scores=[]
    total=0
    for i in range((c+1)//2):
        d=c-2*i
        f,g=side(a,p,d)*V,side(b,q,d)*A
        total+=comb(c,i)*max(f,g)
        scores.append((f>g)-(f<g))
    if c%2==0:
        total+=comb(c,c//2)*A*V
    edge=max(H(a+c,a+c-p)*V,A*H(b+c,b+c-q))
    return total,edge,scores

# Validate the per-pair inequality by brute force, including empty fibres.
checks=0
for a in range(1,9):
    for b in range(1,9):
        for p in range(1,a+3):
            for q in range(1,b+3):
                s,t=a-p,b-q
                for d in range(1,8):
                    cap=max(side(a,p,d)*H(b,t),side(b,q,d)*H(a,s))
                    for x in range(d+1):
                        for y in range(d+1):
                            v=H(a,s-x)*H(b,t+y)+H(a,s+x)*H(b,t-y)
                            assert v<=cap
                            checks+=1
print("exact individual rank-pair checks",checks,flush=True)

def sweep(cases,label):
    hist=Counter()
    worst=None
    worst_tied=None
    worst_switch=None
    perparity=Counter()
    for p,q,a,c,b in cases:
        n=a+c+b
        cap,edge,signs=envelope(p,q,a,c,b)
        opt=B(n,p,q)
        assert cap>=edge
        hist['splits']+=1
        hist['mixed winning sides']+=(cap>edge)
        hist['envelope equals B']+=(cap==opt)
        hist['envelope exceeds B']+=(cap>opt)
        if cap>opt:
            perparity[((a-p)%2,(b-q)%2,c%2)]+=1
            r=(Fraction(cap,opt),p,q,a,c,b,cap,edge,opt)
            if worst is None or r>worst:
                worst=r
            if edge==opt and (worst_tied is None or r>worst_tied):
                worst_tied=r
        ss=[s for s in signs if s]
        switches=sum(u!=v for u,v in zip(ss,ss[1:]))
        if worst_switch is None or switches>worst_switch[0]:
            worst_switch=(switches,(p,q,a,c,b),ss)
    print(label,dict(hist),"excess by (a-p,b-q,c) parities",dict(perparity),
          "max switches",worst_switch,flush=True)
    for name,row in (("worst",worst),("worst with edge=B",worst_tied)):
        if row:
            print(name,row[1:],"exact cap/B",row[0],flush=True)

def exhaustive(N):
    for a in range(2,N-2):
        for b in range(2,N-a):
            for p in range(2,a+1):
                for q in range(p,b+1):
                    if p==q and a>b:
                        continue
                    for c in range(1,N-a-b+1):
                        yield p,q,a,c,b
sweep(exhaustive(48),"all n<=48, a>=p,b>=q, up to exchange")

def larger():
    for p,q in ((2,2),(2,7),(4,4),(4,12),(8,12),(12,25),
                (24,24),(24,48),(64,64),(64,127),(127,255)):
        for s in (0,1,2,5,12,23,48,95,160):
            for t in (0,1,2,5,12,23,48,95,160):
                for c in (3,6,9,16,31,48,65,96,129):
                    yield p,q,p+s,c,q+t
sweep(larger(),"larger shared ranks, c<=129")
```
