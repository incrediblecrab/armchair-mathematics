```python
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter
import numpy as np
from scipy.optimize import linprog

# Try to separate the unequal-delay obstruction into two universal bounds,
# with B(r) = (2 * sum r_i^2 + max r_i^2) / 3.
# Analytic half: (E |sum r_i X_i|)^2 <= B(r).
# Support half: every active j has a mixture of supports all containing j
# whose inclusion probabilities on the other active bits are >= 2/3.
def games(n):
    N = 1 << n
    ranks = [tuple((a >> i).bit_count() for i in range(n)) for a in range(N)]
    up = [sum(1 << b for b,q in enumerate(ranks) if all(x<=y for x,y in zip(p,q)))
          for p in ranks]
    down = [sum(1 << b for b in range(N) if up[b] >> a & 1) for a in range(N)]
    w = sum(1 << a for a in range(N) if up[N-1-a] >> a & 1)
    l = sum(1 << (N-1-a) for a in range(N) if w >> a & 1)
    def rec(w,l):
        rem = ((1<<N)-1) ^ (w|l)
        if not rem:
            yield w
        else:
            a = (rem & -rem).bit_length()-1
            for b in (a,N-1-a):
                x,y = w|up[b],l|down[N-1-b]
                if not x&y:
                    yield from rec(x,y)
    yield from rec(w,l)

def profile(w,n):
    N = 1<<n
    f = np.array([1 if (w>>a)&1 else -1 for a in range(N)],dtype=int)
    for i in range(n):
        k=1<<i
        M=f.reshape(-1,2*k)
        x,y=M[:,:k].copy(),M[:,k:].copy()
        M[:,:k],M[:,k:]=x+y,x-y
    v=[-int(f[1<<i]) for i in range(n)]
    J=[i for i in range(n) if v[i]]
    top=[]
    for s in sorted(map(int,np.flatnonzero(f)),key=int.bit_count,reverse=True):
        if not any(s&t==s for t in top):
            top.append(s)
    return J,top,sorted((Q(u,N) for u in v),reverse=True)

def analytic(v):
    # For sorted r, the quadratic weights in B are (1,2/3,...).
    # Weighted pool-adjacent-violators gives the exact dual norm on this cone.
    pools=[]
    for i,a in enumerate(v):
        pools.append((a,Q(2 if i else 3,3)))
        while len(pools)>1 and pools[-2][0]*pools[-1][1] < pools[-1][0]*pools[-2][1]:
            a,b=pools.pop()
            c,d=pools.pop()
            pools.append((a+c,b+d))
    return sum(a*a/b for a,b in pools)

def check_link(J,top,j):
    L=[s for s in top if s>>j&1]
    oth=[i for i in J if i!=j]
    m=len(L)
    rows=[[int(bool(s>>i&1)) for s in L] for i in oth]
    if all(3*sum(row)>=2*m for row in rows):
        return True,None
    for inds in combinations(range(m),3):
        if all(sum(row[t] for t in inds)>=2 for row in rows):
            return True,None
    A=np.array(rows)
    z=linprog(np.zeros(m),A_ub=-A,b_ub=np.full(len(oth),-2/3),
              A_eq=np.ones((1,m)),b_eq=[1],bounds=(0,None),method='highs')
    if z.success:
        p=[Q(float(x)).limit_denominator(10000) for x in z.x]
        if sum(p)==1 and min(sum(x*y for x,y in zip(row,p)) for row in rows)>=Q(2,3):
            return True,None
    # Seek exact failure: a probability vector on other coordinates giving
    # every support in this link strictly less than 2/3 mass.
    h=linprog([0]*len(oth)+[1],A_ub=np.column_stack([A.T,-np.ones(m)]),
              b_ub=np.zeros(m),A_eq=[[1]*len(oth)+[0]],b_eq=[1],bounds=(0,None))
    if h.success:
        p=[Q(float(x)).limit_denominator(10000) for x in h.x[:-1]]
        k=max(sum(pi*row[t] for row,pi in zip(rows,p)) for t in range(m))
        if sum(p)==1 and k<Q(2,3):
            return False,(j,L,oth,p,k)
    return None,None

for n in range(1,9):
    c=Counter()
    example=None
    worst=Q(0)
    worst_nd=Q(0)
    for w in games(n):
        J,top,v=profile(w,n)
        val=analytic(v)
        worst=max(worst,val)
        if len(J)>1:
            worst_nd=max(worst_nd,val)
        ok=True
        for j in J:
            ans,ce=check_link(J,top,j)
            if ans!=True:
                ok=ans
                if ce and example is None:
                    example=(hex(w),J,top,ce)
                break
        c[ok]+=1
    print(n,"analytic max",worst,"nondictator max",worst_nd,
          "link property",dict(c),"first exact obstruction",example,flush=True)
```
