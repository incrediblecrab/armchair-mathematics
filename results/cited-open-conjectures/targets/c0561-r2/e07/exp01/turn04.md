```python
from math import comb
from fractions import Fraction
from importlib.util import find_spec
import shutil
import sympy as sp

x = sp.symbols("x")
def fall(z, j):
    return sp.prod(z-i for i in range(j))

for k, mask in [(5, 4294036992), (6, 18446177232128356384)]:
    # s=|I|-b fixes the bulk rank d+1-s. For a p-tag probe,
    # every orbit with k-p-1 <= s <= p realizes EVERY bulk trace.
    # Therefore the union of tag patterns in this band has VCdim < p.
    # The bands are nested, and every new shell has constant orbit weight.
    prefix = 0
    used = set()
    shells = []
    for p in range(k//2, k+1):
        band = set(range(k-p-1, p+1))
        shell = sorted(band-used)
        # Within each s, the chosen tags form an antichain on levels s,s+1:
        # otherwise two members with identical bulk part are comparable.
        # Its size is at most the larger of those two tag levels, by LYM.
        capacity = sum(max(comb(k,j) for j in (s,s+1) if 0<=j<=k)
                       for s in shell)
        cap = min(sum(comb(k,i) for i in range(p)), prefix+capacity)
        shells.append((shell, cap-prefix))
        print("k,p",k,p,"new s",shell,"shell capacity",capacity,
              "Sauer prefix cap",sum(comb(k,i) for i in range(p)),
              "effective prefix cap",cap)
        prefix, used = cap, band
    assert used==set(range(-1,k+1))
    # Abel summation: these prefix caps give an upper bound by assigning
    # their successive increments to the successively lighter shells.
    def upper(d):
        return sum(c*comb(2*d+3-k,d+1-S[0]) for S,c in shells)
    # Multiply target-minus-bound by (d+3)(d+2)!^2/(2d+3-k)! > 0.
    scaled_target = fall(2*x+3,k)*(x+2)*(x+1)
    scaled_upper = sum(c*(x+3)*fall(x+2,1+S[0])*fall(x+2,k-S[0])
                       for S,c in shells)
    polynomial = sp.Poly((scaled_target-scaled_upper).subs(x,x+6),x)
    print("scaled gap at d=x+6, descending coefficients:",polynomial.all_coeffs())
    print("all-d strict exclusion:",all(v>=0 for v in polynomial.all_coeffs())
          and polynomial.TC()>0)
    for d in (6,7,9,11,16,30):
        z=upper(d); target=comb(2*d+3,d)
        print("d",d,"upper",z,"target",target,"gap",target-z)
    # Decode and independently validate the previous search's best assignment.
    Ilist=[i for i in range(1<<k) if mask>>i&1]
    print("lower-only incumbent patterns by size:",
          [[i for i in Ilist if i.bit_count()==s] for s in range(k+1)])
    print("incumbent shell counts:",
          [sum(i.bit_count() in S for i in Ilist) for S,_ in shells])
    for d in (6,2*k-1,30):
        m=2*d+3-k
        cert=[]
        for P in range(1<<k):
            q=d+1-P.bit_count()
            traces={(I&P,t) for I in Ilist for t in range(q+1)
                    if t<=d+1-I.bit_count()<=m-q+t}
            missing=next(((R,t) for R in range(1<<k) if R&P==R
                          for t in range(q+1) if (R,t) not in traces),None)
            assert missing is not None
            cert.append(missing)
        print("verified incumbent",k,d,sum(comb(m,d+1-i.bit_count()) for i in Ilist),
              "probe types with missing traces",len(cert))
print("optimization backends:",
      [p for p in ("pysat","pypblib","ortools","z3","pyscipopt","dd","numba")
       if find_spec(p)],
      [p for p in ("g++","scip","highs","z3","cadical","kissat","minizinc")
       if shutil.which(p)])
```
