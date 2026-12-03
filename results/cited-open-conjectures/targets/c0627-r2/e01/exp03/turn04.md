```python
from itertools import product
from collections import Counter
import numpy as np

# The eleven residual two-diagonal boxes have c,d<q/9. Write
# E=c+d-35 for the total axis deficit from q-4. If c>=d, use s=q-max(a)
# on a maximizing pivot and t=0. Otherwise use t=ceil((q-a[4])/3)
# on pivot 4 and s=0. In both cases the sum of absolute imbalances is
# q+3u, where u is the selected diagonal count. Audit the worst-case
# bounds; no sampling of axis profiles is needed.
for q in (27,81,243,729,2187):
    n=0
    mins=None
    for c,d in product(range(q//9),repeat=2):
        E=c+d-35
        if E<0: continue
        u=(4+E//5) if c>=d else (4+E+2)//3
        margins=(max(c,d)-u, q-4-E-2*u, q-3*u,
                 4*(q-u), 4*q+30-2*(c+d)-2*u)
        assert min(margins)>=0
        mins=margins if mins is None else tuple(map(min,mins,margins))
        n+=1
    print("residual q, diagonal pairs, minimum feasibility margins:",q,n,mins)

# Three-column experiment: rank five, all ordered nonempty block sizes.
# Column j has heights (1,h_j,h_j^2) on the three blocks. Allow the
# symmetric multiplicity m_i of +/-e_i to vary independently by axis.
q=27
cap=q-4
def losses(n,budget):
    if n==0:
        yield ()
    else:
        for i in range(budget+1):
            for tail in losses(n-1,budget-i):
                yield (i,)+tail
# D=total diagonal capacity=35+2*sum(loss); D<=3*(q-1).
m=cap-np.array(list(losses(5,(3*(q-1)-35)//2)),dtype=np.int16)
M=m.sum(axis=1,dtype=np.int16)
D=10*q-5-2*M
goal=5*q
print("ordered symmetric-axis profiles:",len(m),"D range:",int(D.min()),int(D.max()))
for n1 in range(1,4):
    for n2 in range(1,5-n1):
        sizes=(n1,n2,5-n1-n2)
        blocks=np.split(m,[n1,n1+n2],axis=1)
        lo=[b.min(axis=1) for b in blocks]
        hi=[b.max(axis=1) for b in blocks]
        # lim[h] is the largest multiplicity of column type h that
        # can avoid a witness using only that type and signed axes.
        # q copies always work by adding (5q-q)/2 opposite-axis pairs.
        assert M.min()>=2*q
        lim=np.full((q,len(m)),q-1,dtype=np.int16)
        for h in range(q):
            for u in range(1,q):
                r=[(u*w)%q for w in (1,h,h*h)]
                r=[min(x,q-x) for x in r]
                smallest=sum(n*x for n,x in zip(sizes,r))
                L=goal-u
                bound=np.minimum(L,2*M-L)
                ok=(lo[0]>=r[0])&(lo[1]>=r[1])&(lo[2]>=r[2])
                if (L-smallest)%2:
                    flip=np.zeros(len(m),dtype=bool)
                    for j in range(3):
                        flip |= (hi[j]>=q-r[j]) & (smallest+q-2*r[j]<=bound)
                    ok &= flip
                else:
                    ok &= smallest<=bound
                np.minimum(lim[h],u-1,out=lim[h],where=ok)
        # Repeated column types can be pooled. Thus the sum of the three
        # largest distinct-type limits bounds any unresolved total.
        top=np.partition(lim,-3,axis=0)[-3:].sum(axis=0)
        unresolved=np.flatnonzero(top>=D)
        print("blocks, certified profiles, unresolved, min D-minus-limit:",
              sizes,len(m)-len(unresolved),len(unresolved),int((D-top).min()))
        if len(unresolved):
            i=unresolved[0]
            print("  unresolved by D:",sorted(Counter(D[unresolved].tolist()).items()))
            print("  first axes, D, top three (limit,h):",m[i].tolist(),int(D[i]),
                  sorted([(int(lim[h,i]),h) for h in range(q)],reverse=True)[:3])
```
