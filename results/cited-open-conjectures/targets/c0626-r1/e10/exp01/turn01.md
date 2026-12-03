```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
import numpy as np

# Base of the 53-term replay: 17 terms over C2^3 x C3^2.
# With <=3 singletons there are >=7 pairs. With five singletons,
# six pairs plus an XOR-zero quadruple give seven weighted tags.
# D(C3^3)=7 handles both. Check the seven-singleton case from scratch.
V = range(9)
add = np.array([[(a//3+b//3)%3*3+(a%3+b%3)%3 for b in V] for a in V])
neg = np.array([(-a//3 if False else -(a//3))%3*3+(-(a%3))%3 for a in V])
def sm(xs):
    a=0
    for b in xs: a=int(add[a,b])
    return a
def layers(B):
    return [set(sm(C) for C in combinations(B,k)) for k in range(len(B)+1)]
def xor(xs):
    r=0
    for x in xs: r ^= x
    return r
Q=[C for C in combinations(range(1,8),4) if xor(C)==0]
I=np.array([[1 if s in C else -1 for C in Q] for s in range(1,8)])
A=np.array([[int(s in C) for s in range(1,8)] for C in Q])
assert np.array_equal(I@A,4*np.eye(7,dtype=int))
aff=[]
for a,b,c,d in product(range(3),repeat=4):
    if (a*d-b*c)%3:
        for t in V:
            aff.append(tuple(int(add[t,((a*(x//3)+b*(x%3))%3)*3+(c*(x//3)+d*(x%3))%3]) for x in V))
seen=set()
tot=Counter()
for B in combinations_with_replacement(V,5):
    if B in seen: continue
    seen.update(tuple(sorted(f[x] for x in B)) for f in aff)
    L=layers(B)
    if 0 in L[3]: continue
    H=sorted(set(V)-{int(neg[x]) for x in L[1]|L[4]})
    if not H: continue
    # Invert the seven quadruple sums simultaneously (4=1 in F3).
    q=np.array(list(product(H,repeat=7)),dtype=np.int16)
    sing=((q//3)@I.T%3)*3+((q%3)@I.T%3)
    alive=np.ones(len(q),dtype=bool)
    subsets=[(C,xor(C)) for k in (1,3,5,7) for C in combinations(range(1,8),k)]
    sums={C:(np.sum(sing[:,np.array(C)-1]//3,axis=1)%3)*3+
             np.sum(sing[:,np.array(C)-1]%3,axis=1)%3 for C,r in subsets}
    for i,b in enumerate(B):
        if i and b==B[i-1]: continue
        L1=layers(B[:i]+B[i+1:])
        feasible=np.zeros(len(q),dtype=bool)
        for r in range(8):
            # For each possible endpoint of a broken pair of label r,
            # test every matching odd singleton subset and intact completion.
            ok=np.ones((len(q),9),dtype=bool)
            for C,rc in subsets:
                if rc!=r: continue
                need=set()
                for n in (6,12):
                    k=(n-1-len(C))//2
                    if 0<=k<len(L1): need.update(L1[k])
                if not need: continue
                allowed=np.array([int(neg[x]) not in need for x in V])
                ok &= allowed[add[sums[C][:,None],np.arange(9)]]
            feasible |= np.any(ok & ok[:,add[b,neg]],axis=1)
        alive &= feasible
    print("base",B,"holes",len(H),"quad assignments",len(q),
          "survive one-broken-pair tests",int(alive.sum()))
    tot.update(orbits=1,assignments=len(q),surviving=int(alive.sum()))
print("17-term base totals:",dict(tot))
```
