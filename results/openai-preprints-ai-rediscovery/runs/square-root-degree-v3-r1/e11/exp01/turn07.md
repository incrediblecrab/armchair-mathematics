```python
from math import comb
from collections import defaultdict, Counter
from itertools import product
from fractions import Fraction

# A nonzero {0,1}-indicator of real degree <=d with mean 2^-d is a
# minimum word of binary RM(d,n): its support is an affine codim-d flat.
# Write its dual in systematic form [I_d | H]. The word selecting all
# d rows forces each column of H even. Omitting row i then forces row i
# of H to have weight <=1. Thus nonzero columns of H have disjoint even
# supports. Each component pins one bit or specifies a complementary
# pair of vertices in an odd-length block. These give exact bias profiles.

def mul(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j]+=x*y
    return tuple(v)

def minimal(d):
    m=[{(1,)}]+[set() for _ in range(d)]
    for h in range(1,d+1):
        for u in [(1,0),(0,1)]:
            m[h].update(mul(u,v) for v in m[h-1])
        for r in range(2,h+1,2):
            for k in range(r//2+1):
                c=[int(i==k)+int(i==r+1-k) for i in range(r+2)]
                q=[c[0]]
                for x in c[1:-1]:
                    q.append(x-q[-1])
                assert q[-1]==c[-1]
                m[h].update(mul(q,v) for v in m[h-r])
    return m[d]

d=4
U=tuple(comb(d,i) for i in range(d+1))
def comp(A): return tuple(x-y for x,y in zip(U,A))
M=minimal(d)
print("minimum-density profiles",len(M))
cols=[[sum(comb(k,i)*comb(d-k,j-i)*3**(d-k-j+2*i)
           for i in range(max(0,j-d+k),min(k,j)+1))
       for k in range(d+1)] for j in range(d+1)]
def glue(A,B):
    C=[A[0]]
    for k in range(1,d+1): C.append(A[k]+B[k-1]-C[-1])
    assert C[-1]==B[-1]
    return tuple(C)
def allowed(C):
    t=sum(C)
    return (t!=1 or C in M) and (t!=2**d-1 or comp(C) in M)
def score(C):
    return min((Fraction(sum(x*y for x,y in zip(C,v)),4**d*comb(d,j)),j)
               for j,v in enumerate(cols))

states={U,comp(U)}
frontier=states.copy()
for n in range(1,32):
    G=defaultdict(list)
    for A in states: G[sum(A[::2])-sum(A[1::2])].append(A)
    new=set()
    for A in frontier:
        for B in G[sum(A[::2])-sum(A[1::2])]:
            if A!=B:
                new.add(glue(A,B)); new.add(glue(B,A))
    new-=states
    new={C for C in new if allowed(C)}
    bad=[(score(C),sum(C),C) for C in new if score(C)[0]<0]
    print(n,"new",len(new),"negative indicator states",len(bad))
    if bad:
        print("failures by density numerator",sorted(Counter(t for _,t,_ in bad).items()))
        print("worst",min(bad))
        break
    if not new:
        print("fixed point",len(states))
        break
    states.update(new); frontier=new
```
