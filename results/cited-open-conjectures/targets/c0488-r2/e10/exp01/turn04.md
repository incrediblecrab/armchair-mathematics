```python
from math import comb
from functools import lru_cache
from collections import Counter

def at(h,i):
    return h[i] if 0 <= i < len(h) else 0

@lru_cache(None)
def mac(v,i):
    w=0
    for j in range(i,0,-1):
        if not v: break
        t=j
        while comb(t+1,j)<=v: t+=1
        v-=comb(t,j)
        w+=comb(t+1,j+1)
    return w

@lru_cache(None)
def ci(ds):
    c=(1,)
    for d in ds:
        c=tuple(sum(c[max(0,i-d+1):i+1]) for i in range(len(c)+d-1))
    return c

def dual(h,ds):
    c=ci(ds)
    return tuple(x-at(h,len(c)-1-i) for i,x in enumerate(c))

def fits(h,ds):
    z=dual(h,ds)
    return (len(h)<=len(z) and min(z)>=0 and
            (not any(z) or (z[0]==1 and at(z,1)<=len(ds) and
             all(z[j+1]<=mac(z[j],j)-(z[j]>0 and j>=max(ds)-1)
                 for j in range(1,len(z)-1)))))

def profiles(n):
    def rec(h):
        q=next((i for i in (2,3) if at(h,i)<comb(n+i-1,i)),4)
        if fits(h,(q,)+(4,)*(n-1)): yield h
        i=len(h)-1
        for v in range(1,1+min(27-sum(h),mac(h[-1],i)-(i>=3))):
            yield from rec(h+(v,))
    yield from rec((1,n))

P=[(),(1,)]+[h for n in range(1,5) for h in profiles(n)]
bad3={h for h in P if at(h,1)<=3 and sum(h[6:])>=2}
assert len(bad3)==2
for h in bad3:
    assert not fits(h,(3,3,4))
    # In the common-factor case, the residual has h(2)<=2;
    # strict Macaulay growth starting at degree 3 makes h(5)=0.
    assert 10-h[3]>=4 and h[6]>ci((4,4))[6]+max(
        at(b,5) for b in P if at(b,1)<=3 and at(b,2)<=6-(10-h[3]))

# Work entirely after Artinian reduction. For a linear form l:
# C=A/(l), B=R/(I:l), h_A(i)=h_C(i)+h_B(i-1), and B,C are quotients of A.
A={h for h in P if sum(h)==27 and at(h,1)==4 and
   sum(h[6:])>=2 and fits(h,(2,4,4,4))}
C=[c for c in P if at(c,1)<=3 and c not in bad3]
def add(c,b):
    return tuple(at(c,i)+at(b,i-1) for i in range(max(len(c),len(b)+1)))

cuts=[(a,c,b) for c in C for b in P if sum(c)+sum(b)==27
      and (a:=add(c,b)) in A and all(x<=at(a,i) for i,x in enumerate(b))]
print("bad quaternary numerical profiles:",len(A),
      "h(3) histogram",sorted(Counter(h[3] for h in A).items()))
print("all possible hyperplane trace lengths:",sorted({sum(c) for _,c,_ in cuts}))
assert all(sum(c)<=12 for _,c,_ in cuts)

# Without a (2,3,3,4) link the cubics have a common projective curve
# in P^3; it is planar since a nonplanar integral curve has H(3)>=10.
# Cut with a plane containing that curve, so h_C(3)>=4.
curve=[(a,c,b) for a,c,b in cuts if at(c,3)>=4]
print("planar-curve cuts:",len(curve),"distinct A:",len({a for a,_,_ in curve}))
print("residual (embedding dimension,length,h2,h3):",
      sorted({(at(b,1),sum(b),at(b,2),at(b,3)) for _,_,b in curve}))

# If B has a linear equation l', A/(l') surjects onto B.
# Otherwise h_B(2)=3,h_B(3)=4=3^{<2>}. Quadrics alone persist
# with Hilbert polynomial i+1, so their projective base contains a line.
# The seven quadrics are the full space of quadrics through that line.
# Take l' vanishing on the line: l' B_1=0, len(B/(l'))=len(B)-1.
forced=set()
for a,c,b in curve:
    if at(b,1)==4:
        assert b[2:4]==(3,4)
        forced.add(sum(b)-1)
    else:
        forced.add(sum(b))
print("forced lower bounds for an alternative trace:",sorted(forced))
assert not forced or min(forced)>max(sum(c) for _,c,_ in cuts)

# Independent link arithmetic in the same Artinian ring.
D=(2,3,3,4)
E=(2,2,3,4)
print("first link: residual length,H(2) cap",sum(ci(D))-27,sum(ci(D)[:3])-27+25)
print("common quadratic factor: trace and colon length caps",sum(ci((3,3,4))),4)
print("second link: residual length, reversed layer for extra quadric",
      sum(ci(E))-45,len(ci(E))-1-2)
```
