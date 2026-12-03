```python
from math import comb, isqrt
from fractions import Fraction as F
from functools import cache
import numpy as np
from scipy.optimize import linprog

# Gray rim, any subset of its non-rim cube edges, arbitrary rim gaps.
# D is a bound on the number of direction labels needed: edges at any
# one mark must have distinct labels, and its bit-0 rim edge has label 0.
# The same label can represent many high bits if at most one is present
# at any mark. Each Gray bit gets one fixed label throughout the graph.
Q = 10**15
@cache
def sqhi(d,e):
    if d == e:
        return F(0)
    return F(1,d)+F(1,e)-F(2*isqrt(Q*Q//(d*e)),Q)

def leaf_budgets(D):
    ds = range(3,D+1)
    yield "quarter", [F(1,4) for d in ds]

    # Starting with the forward rim path, switch the parent of v to
    # an earlier chord-neighbor in H if v-1 is outside H. Each switched
    # tail v-1 is a leaf. Include each mark outside H with probability q.
    # Average the two path orientations; 2-q^left-q^right >= 1-q^(d-2).
    for j in range(10,20):
        q = F(j,20)
        yield "switch:"+str(q), [q*(1-q**(d-2))/2 for d in ds]

    # Choose K=2^m syndromes. Map bit 0 to one nonzero vector, and
    # randomly assign the other D-1 direction labels to the remaining
    # K-2 nonzero vectors with balanced multiplicities. A vertex syndrome
    # is the XOR of its set bits' vectors. H is one random syndrome class.
    # H is independent. Choose one incident star edge per neighbor of H.
    # Connect these stars along the rim: suppress all non-star marks,
    # use <= |H|-1 links between stars, then hang unused gap interiors
    # as paths. This preserves at least |N(H)|-2|H| leaves, also under
    # further subdivision. The expected bound charges ZERO to degree 2.
    for K in (4,8,16,32,64,128):
        m,r = divmod(D-1,K-2)
        def charge(d):
            den = comb(D-1,d-1)
            distinct = sum(c*(1-F(comb(D-1-a,d-1),den))
                           for c,a in ((K-2-r,m),(r,m+1)) if c)
            return (distinct-1)/K
        assert charge(2) == 0
        yield "stars:"+str(K), [charge(d) for d in ds]

def check(D):
    methods = list(leaf_budgets(D))
    names,values = zip(*methods)
    v = np.array(values,dtype=float)
    pairs = [(d,e) for d in range(3,D+1) for e in range(d,D+1)]
    ds,es = np.array(pairs).T
    # At maximum S all rim gaps may be taken long. Split each mark's
    # total budget and its two rim incidences evenly over its d-2 chords.
    # Check every possible chord endpoint degree pair, not just averages.
    def cost(d,e):
        return 2*sqhi(d,2)/(d-2)+2*sqhi(e,2)/(e-2)+sqhi(d,e)
    costs = [cost(d,e) for d,e in pairs]
    A = (v[:,ds-3]/(ds-2)+v[:,es-3]/(es-2)).T
    l = len(names)
    lp = linprog([0]*l+[-1],A_ub=np.column_stack((-A,np.ones(len(pairs)))),
                 b_ub=-np.array(costs,dtype=float),A_eq=[[1]*l+[0]],b_eq=[1],
                 bounds=[(0,1)]*l+[(None,None)],method="highs")
    assert lp.success,lp.message
    # LP only suggests a certificate. All acceptance is rational.
    c = [max(0,round(float(x)*10**9)) for x in lp.x[:-1]]
    total = sum(c)
    assert total
    c = [F(x,total) for x in c]
    budget = [sum(w*row[i] for w,row in zip(c,values) if w)
              for i in range(D-2)]
    least,pair = min((budget[d-3]/(d-2)+budget[e-3]/(e-2)-cost0,(d,e))
                     for (d,e),cost0 in zip(pairs,costs))
    coeff = [(nm,str(w)) for nm,w in zip(names,c) if w]
    if least >= 0:
        print("D",D,"CERTIFIED; worst degree pair",pair,
              "per-chord slack >=",least.numerator*Q//least.denominator,"/",Q)
        return (D,coeff,pair,str(least))
    print("D",D,"not certified by this mixture; limiting pair",pair)
    return None

best = None
for D in (9,12,16,20,24,28,32,40,48,64,80,96):
    x = check(D)
    if x:
        best = x
print("Largest successful certificate (D, convex weights, worst pair, exact slack):",best)
if best:
    D = best[0]
    print("Covers all subsets through dimension",D,
          "and all dimensions at circular rim span <=",2**(D-1)-1,
          "by giving bits b >= D-1 one shared direction label.")
```
