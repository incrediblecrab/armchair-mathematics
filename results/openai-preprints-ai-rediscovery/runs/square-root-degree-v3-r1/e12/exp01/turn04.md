```python
from itertools import product, combinations_with_replacement
from functools import lru_cache
from fractions import Fraction
from math import comb, isqrt
from collections import Counter
import numpy as np
from scipy.optimize import linprog

@lru_cache(None)
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def compressed_cap(rows):
    # Merge any pair of columns never fixed oppositely WITHIN a row.
    # This preserves between-row conflicts. For each duplicated literal,
    # pad its row with the same sign on a coordinate now free in that row.
    # Stop at max width or when the within-row opposite graph is complete.
    w=max((p+m for (p,m),c in rows.items() if c),default=0)
    E=sum(c*p*m for (p,m),c in rows.items())
    return max(w,(1+isqrt(1+8*E))//2)

def possible(rows,n):
    rows={s:c for s,c in rows.items() if c}
    n=min(n,compressed_cap(rows))
    if any(p+m>n for p,m in rows):
        return False
    for k in range(n+1):
        if sum(c*C(n-p-m,k-m) for (p,m),c in rows.items())>C(n,k):
            return False
    for swap in (False,True):
        rr={(m,p) if swap else (p,m):c for (p,m),c in rows.items()}
        # Minus sets must be distinct. If a plus-only row occurs, every
        # other minus set meets its plus set. One-minus rows need at least
        # choose(q1,2) directed conflicts between their distinct minus bits.
        pure=[p for (p,m),c in rr.items() if m==0]
        if sum(c for (p,m),c in rr.items() if not m)>1:
            return False
        for r in range(1,n+1):
            count=sum(c for (p,m),c in rr.items() if m==r)
            if count>C(n,r)-(C(n-pure[0],r) if pure else 0):
                return False
        one=sum(c for (p,m),c in rr.items() if m==1)
        if sum(c*p for (p,m),c in rr.items() if m==1)<C(one,2):
            return False
    return True

def root_types(q,n):
    for A in product(*(range(c+1) for c in q)):
        for B in product(*(range(q[r]-A[r]+1) if r else range(1) for r in range(3))):
            # In a terminal compressed packing, every other column forms an
            # opposite pair within some row with this column (unless n=5).
            if n>5 and sum(r*A[r]+(5-r)*B[r] for r in range(3))<n-1:
                continue
            if B[1]>1:
                continue
            F=[q[r]-A[r]-B[r] for r in range(3)]
            for plus in (True,False):
                rows=Counter({(5-r,r):F[r] for r in range(3)})
                for r in range(3):
                    if plus and A[r]:
                        rows[4-r,r]+=A[r]
                    if not plus and B[r]:
                        rows[5-r,r-1]+=B[r]
                if not possible(rows,n-1):
                    break
            else:
                yield A,B

pairs=list(combinations_with_replacement(range(3),2))
def vec(A,B):
    return [1,*A,*B,*[A[r]*B[s]+(A[s]*B[r] if s!=r else 0) for r,s in pairs]]
def exact_sep(ts,q,n):
    b=[n,*[(5-r)*q[r] for r in range(3)],*[r*q[r] for r in range(3)],
       *[C(q[r],2) if r==s else q[r]*q[s] for r,s in pairs]]
    rows=[vec(A,B) for A,B in ts]
    # The first seven incidences are equalities, the six pair demands lower
    # bounds. Find a separating functional, then check it over Q exactly.
    res=linprog(np.zeros(13),A_ub=np.array([[-v for v in x] for x in rows]+[b]),
                b_ub=[0]*len(rows)+[-1],bounds=[(None,None)]*7+[(None,0)]*6,
                method="highs")
    if not res.success:
        return None
    y=[Fraction(x).limit_denominator(10**6) for x in res.x]
    dot=lambda x:sum(u*v for u,v in zip(x,y))
    assert dot(b)<0 and all(z<=0 for z in y[7:]) and all(dot(x)>=0 for x in rows)
    return y

for q in product(range(2),range(10),range(27)):
    v=sum(q[r]*(3-r) for r in range(3))
    if v<26 or any(q[r] and v-(3-r)>=26 for r in range(3)):
        continue
    root={(5-r,r):q[r] for r in range(3)}
    cap=compressed_cap(root)
    cases=[]
    for n in range(5,cap+1):
        if not possible(root,n):
            continue
        ts=list(root_types(q,n))
        y=exact_sep(ts,q,n)
        cases.append((n,len(ts),"exact exclusion" if y is not None else "SURVIVES"))
        if y is None:
            print("surviving types",q,n,ts,flush=True)
    print("q",q,"cap",cap,"terminal cases",cases,flush=True)
```
