```python
from itertools import combinations_with_replacement
from collections import Counter
import numpy as np

# Test arbitrary weights and arbitrary invertible affine changes of Walsh masks.
# Class 0 is the common point o; 1+j is H_j (numerator 3, odd part
# of D_j); 4+j is M_j (numerator 2, nonzero even part of D_j);
# 7+j is L_j (numerator 1, remaining points of flat F_j).
val = np.array([7,3,3,3,2,2,2,1,1,1])
D = 2520
assert all(D % k == 0 for k in range(1,11))

def rotate(c):
    return c[:1] + sum((c[i+1:i+3]+c[i:i+1] for i in [1,4,7]), ())
def profiles():
    for k in range(1,11):
        for ids in combinations_with_replacement(range(10),k):
            c = tuple(ids.count(i) for i in range(10))
            if c > min(rotate(c),rotate(rotate(c))) or c[0]>1: continue
            if sum(a*b for a,b in zip(c,val)) <= 16: continue
            h,m,l = c[1:4],c[4:7],c[7:]
            # The images of distinct singleton masks are affinely independent.
            if any(h[j]>3 or c[0]+m[j]>3 or c[0]+h[j]+m[j]>4 or
                   c[0]+h[j]+m[j]+m[(j+1)%3]+l[j]>6 for j in range(3)): continue
            yield c

def cert_rows(c):
    rows = []
    for j in range(3):
        q=(j+1)%3
        F=[i for i in (0,1+j,4+j,4+q,7+j) if c[i]]
        k=sum(c[i] for i in F)
        if k==0: continue
        # Any odd subset of these F-points still XORs into F_j.
        # An even subset of H_q translates that XOR by an element of E_q,
        # a direction of F_j. Pulling back gives a supported row exactly
        # on the chosen singletons, independent of all ambient coordinates.
        for omit in ([-1] if k%2 else F):
            r=[0]*10
            for i in F: r[i]=D-(D//c[i] if i==omit else 0)
            i=1+q
            if c[i]: r[i]=D-(D//c[i] if c[i]%2 else 0)
            rows.append(r)
    return rows

P=list(profiles())
print("nontrivial count profiles modulo rotation",len(P))
# Greedily build an integer mixture. Cauchy-Schwarz upper bound in units
# of 1/256 is sum_i c_i * val_i^2 / marginal_i. Floating point only
# guides the search; each successful mixture is checked exactly below.
from fractions import Fraction
bad=[]
largest=Fraction(0)
hist=Counter()
for start in range(0,len(P),256):
    cs=P[start:start+256]
    rs=[cert_rows(c) for c in cs]
    R=np.array([r+[r[-1]]*(15-len(r)) for r in rs], dtype=np.int64)
    C=np.array(cs)*val**2
    marg=R.sum(axis=1)
    mult=np.full(len(cs),15)
    pending=np.arange(len(cs))
    for it in range(241):
        if not len(pending): break
        m=marg[pending]
        pos=(C[pending]==0)|(m>0)
        inv=1/np.maximum(m,1)
        vals=mult[pending]*D*(C[pending]*inv).sum(axis=1)
        ok=pos.all(axis=1)&(vals<256-1e-8)
        for a in pending[ok]:
            bound=sum(Fraction(int(x)*int(mult[a])*D,int(y)) for x,y in
                      zip(C[a],marg[a]) if x)/256
            assert bound<1
            if bound>largest: largest,largest_c=bound,cs[a]
            hist[it]+=1
        pending=pending[~ok]
        if not len(pending): break
        score=C[pending]/np.maximum(marg[pending],1)**2
        pick=np.einsum('brd,bd->br',R[pending],score).argmax(axis=1)
        marg[pending]+=R[pending,pick,:]
        mult[pending]+=1
    bad.extend(cs[a] for a in pending)
print("exactly excluded",sum(hist.values()),"largest certificate",largest,
      "profile",largest_c,"last success iteration",max(hist))
print("unresolved",len(bad),"by arity",sorted(Counter(map(sum,bad)).items()))
for c in bad[:60]: print(c)
```
