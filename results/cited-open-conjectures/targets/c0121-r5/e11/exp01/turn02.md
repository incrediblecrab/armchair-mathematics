```python
import sys
from pathlib import Path
w = Path("/tmp/a9_separator_h4b04e4i")
sys.path.insert(0,str(w))
from glue import *

src = r'''
from glue import *

@cache
def anti(d):
    return [tuple((i,t-i) for i in range(t//2,max(-1,t-d-1),-1))
            for t in range(2*d+1)]

def triple_test(L,C,R):
    d=len(C)-1
    mid=True
    prefix=True
    for pairs in anti(d):
        i,j=pairs[0]
        central=C[i]*C[j]
        acc=0
        for i,j in pairs:
            f=L[i]*R[j]
            g=L[j]*R[i]
            if max(f,g)>central: mid=False
            h=C[i]*C[j]
            acc+=(h-f) if i==j else 2*h-f-g
            if acc<0: prefix=False
            if not (mid or prefix): return False,False
    return mid,prefix

def gap_interval_witness(a):
    d=len(a[0])-1
    masks=[sum((1<<q) for q,r in enumerate(a) if r[k]) for k in range(d+1)]
    for i in range(d+1):
        m=0
        for j in range(i,d+1):
            m|=masks[j]
            if m and m & (m+(m&-m)):
                return i,j
    return None

def assess(D,E):
    A,B,n=tables(D,E)
    co=tuple(comb(D,k) for k in range(D+1))
    seen=set()
    unmid=unpre=bmid=bpre=holes=0
    worst=None
    for a,info in A.items():
        holes+=(gap_interval_witness(a) is not None)
        for t in zip(a,a[1:],a[2:]):
            if t in seen: continue
            seen.add(t)
            mi,pr=triple_test(*t)
            unmid+=not mi; unpre+=not pr
            if mi:
                bmi=True
            else:
                bmi=triple_test(*(tuple(x*y for x,y in zip(r,co)) for r in t))[0]
            if pr or bmi:
                bpr=True if pr else triple_test(*(tuple(x*y for x,y in zip(r,co)) for r in t))[1]
            else:
                bpr=triple_test(*(tuple(x*y for x,y in zip(r,co)) for r in t))[1]
            bmid+=not bmi; bpre+=not bpr
            if not bpr and worst is None: worst=(info,t)
    print(dict(D=D,E=E,sides=n,A=len(A),B=len(B),non_LC_or_gapped_B=sum(not regular(b) for b in B),
               distinct_triples=len(seen),raw_midpoint_fail=unmid,raw_centered_prefix_fail=unpre,
               binomial_midpoint_fail=bmid,binomial_centered_prefix_fail=bpre,
               interval_mask_gap_rows=holes,first_unresolved=worst),flush=True)
'''
(w/"criteria.py").write_text(src)
from criteria import assess
for d,e in [(2,2),(3,2),(4,2),(3,3)]:
    assess(d,e)
```
