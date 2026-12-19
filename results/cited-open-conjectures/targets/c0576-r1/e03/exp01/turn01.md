```python
from itertools import combinations, combinations_with_replacement
from math import comb
from importlib.util import find_spec
from shutil import which

E = frozenset(range(8))
pairs = [frozenset((i,i+4)) for i in range(4)]
X = pairs[0] | pairs[2]
Q = [p | q for p,q in combinations(pairs,2) if p | q != X]
L = [frozenset(s) for s in combinations(E,2)]
H = Q + [frozenset(s) for s in combinations(E,3)
         if not any(set(s) <= q for q in Q)]
inc = [[i for i,h in enumerate(H) if ell <= h] for ell in L]
assert (len(L),len(H)) == (28,41)

def C(t,j):
    return comb(t,j) if t >= j else 0

def line_row(a,k,b,delta):
    return ((k-1)*b**3-3*delta*b*b,
            (k-1)*C(b,3)+(1-delta)*C(b,2))

# Two-line upper envelope for volume. Write h_l = alpha - x_l - sum_{H>=l} x_H.
# It is nef: for a flag place unit weight on an element of l missing from
# the last flag flat not containing l (include the empty flat).
# For distinct l,j, interval weights imply b_l+b_j<=a; if H contains both,
# c_H>=b_l+b_j by [empty,H] for disjoint lines and [l intersect j,H] otherwise.
# Thus B=(a-b_l-b_j)alpha+b_l h_l+b_j h_j is nef and B-D is effective.
# B^3-D^3=(B-D)(B^2+BD+D^2)>=0: multiply each flat successively
# by nef flag representatives, extending the flag at each step.
def envelope_volume(a,i,m,j,n):
    c = [m*int(iH in inc[i])+n*int(iH in inc[j]) for iH in range(len(H))]
    v = a**3-sum(t**3 for t in c)
    for ell,b in ((i,m),(j,n)):
        k=len(inc[ell])
        delta=a+(k-1)*b-sum(c[s] for s in inc[ell])
        v+=line_row(a,k,b,delta)[0]
    return v

cases=0
for a in range(3,10):
    for i,j in combinations(range(len(L)),2):
        for m in range(1,a):
            assert envelope_volume(a,i,m,j,a-m)==0
            cases+=1
print("two-line envelopes with b_i+b_j=a, all V=0:",cases)

# Anchor a maximum line of height m>=2. For a big class the preceding
# check cuts all other b to <=a-m-1. Every H off its pencil has c_H<=a-m
# by the interval starting at the intersection with the anchor (empty or point).
# Enumerate the anchor pencil exactly up to order. Relax all other line
# and hyperplane rows independently; the result is a LOWER bound on P.
for a in range(3,10):
    bounds={}
    for m in range(2,a):
        t=a-m
        lb=None
        for anchor,I in enumerate(inc):
            k=len(I)
            otherlines=sum(min(line_row(a,len(J),b,d)[1]
                               for b in range(min(m,t-1)+1)
                               for d in range(a-b+1))
                           for i,J in enumerate(inc) if i!=anchor)
            outside=-(len(H)-k)*C(min(a-1,t),3)
            for ex in combinations_with_replacement(range(t),k):
                if sum(ex)>t: continue
                vrow,prow=line_row(a,k,m,t-sum(ex))
                p=(C(a-1,3)+prow-sum(C(m+x,3) for x in ex)
                   +outside+otherlines)
                lb=p if lb is None else min(lb,p)
        bounds[m]=lb
    print("a",a,"relaxed P lower bounds by maximum b",bounds)
print("exact solver modules:",{s:bool(find_spec(s)) for s in
                               ("ortools","z3","pysat","pypblib","pyscipopt")})
print("solver executables:",{s:which(s) for s in ("z3","cvc5","scip","roundingsat")})
```
