```python
from math import comb
from itertools import product

# Stratify by (c,d,A,B): A and B are total losses from the cap m=q-4
# on the positive and negative axes, respectively.
for q in (27,81,243):
    m=q-4
    good=total=0
    worst=None
    for c in range(q):
        for d in range(max(0,35-c),q):
            E=c+d-35
            for A in range(E+1):
                B=E-A
                total+=1
                # Choose a pivot of maximum positive capacity, s=q-a_pivot,
                # t=0. Then s<=S and all other negative capacities are >=m-B.
                S=4+A//5
                if S<=min(c,m-B):
                    # On the other 4 axes, after taking s negative copies
                    # each, we need 2(q-s) pairs. The available number is
                    # at least 4(m-s) - (A-5(s-4)) - B.
                    assert 2*q-36+3*4-E >= 0
                    good+=1
                elif worst is None:
                    worst=(c,d,A,B)
    print("q, universally certified strata, total strata, first unresolved:",
          q,good,total,worst)

# Independently count *indexed* target-length zero sums on a boundary example.
# One negative axis takes the entire 17-copy loss at q=27.
q=27
a=[23]*5
b=[6,23,23,23,23]
c=d=26
v=(-2,-1,1,2,3)
K=5*q
assert sum(a+b)+c+d==10*q-5
N=0
occupied=0
first=None
for s,t in product(range(c+1),range(d+1)):
    L=K-s-t
    ways=[1]+[0]*L
    for x,y,w in zip(a,b,v):
        kernel={}
        for pos in range(x+1):
            neg=(pos+s+w*t)%q
            if neg<=y:
                n=pos+neg
                kernel[n]=kernel.get(n,0)+comb(x,pos)*comb(y,neg)
        nxt=[0]*(L+1)
        for n,wt in kernel.items():
            for j in range(L+1-n):
                nxt[j+n]+=ways[j]*wt
        ways=nxt
    if ways[L]:
        if first is None: first=(s,t,ways[L])
        occupied+=1
        N+=comb(c,s)*comb(d,t)*ways[L]
print("boundary example: viable (s,t), first (s,t,axis-index choices), N_135:",
      occupied,first,N)
```
