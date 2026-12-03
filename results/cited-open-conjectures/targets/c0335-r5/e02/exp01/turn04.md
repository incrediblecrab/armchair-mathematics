```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache

# Test a transfer immediately below the complete profile, at three
# different positions relative to a boundary between root branches.
# At depth h, C has k full parents followed by empty parents.
# R changes the last full and first empty counts from (d,0) to (d-1,1).
def quotient(d, h, k, rival):
    types, children = {}, []

    def intern(ids):
        key = tuple(sorted(Counter(ids).items()))
        if key not in types:
            types[key] = len(children)
            children.append(key)
        return types[key]

    leaf = intern([])
    width = (d+1)*d**(h-1)
    assert 0 < k < width

    def terminal(i):
        if rival and i == k-1:
            return d-1
        if rival and i == k:
            return 1
        return d if i < k else 0

    @lru_cache(None)
    def uniform(levels, arity, bottom):
        if not levels:
            return intern([leaf]*bottom)
        return intern([uniform(levels-1, d, bottom)]*arity)

    def shape(start, size, levels, arity):
        a, b = terminal(start), terminal(start+size-1)
        if a == b:  # terminal counts are nonincreasing
            return uniform(levels, arity, a)
        step = size//arity
        return intern([shape(start+i*step, step, levels-1, d)
                       for i in range(arity)])

    root = shape(0, width, h, d+1)
    par, mult, pop = [], [], []

    def visit(t, parent, multiplicity, size):
        v = len(par)
        par.append(parent)
        mult.append(multiplicity)
        pop.append(size)
        for child, count in children[t]:
            visit(child, v, count, size*count)

    visit(root, -1, 1, 1)
    # q counts full-degree vertices in C. R has q-1 such vertices
    # and two other internal vertices with excess degrees d-1 and 1.
    q = 1 + (d+1)*(d**(h-1)-1)//(d-1) + k
    assert sum(pop) == d*q+2
    return par, mult, pop

def iterate(Q, x):
    par, mult, pop = Q
    sub = x.copy()
    for i in range(len(x)-1, 0, -1):
        sub[par[i]] += mult[i]*sub[i]
    total = sub[0]
    y = [sum(a*b for a,b in zip(pop[1:],sub[1:]))]
    for i in range(1,len(x)):
        y.append(y[par[i]] + total - 2*sub[i])
    return y

def enclose(Q, x, scale):
    y = iterate(Q, x)
    return (min(scale*b//a for a,b in zip(x,y)),
            max(-(-scale*b//a) for a,b in zip(x,y)))

def compare(d, h, k):
    C, R = (quotient(d,h,k,r) for r in (False,True))
    n = sum(C[2])
    s = 10**8*n
    xc, xr = [1]*len(C[0]), [1]*len(R[0])
    for t in range(129):
        if t in (12,24,40,64,96,128):
            lc,uc = enclose(C,xc,s)
            lr,ur = enclose(R,xr,s)
            lo,hi = lr-uc,ur-lc
            # This also resolves gaps of order 1/n for enormous n.
            if (lo>0 or hi<0) and hi-lo <= 8:
                return n,lo,hi,t
        xc,xr = iterate(C,xc),iterate(R,xr)
    return n,lo,hi,t

stats = Counter()
failures = []
# j picks the number of root branches filled up to the boundary.
# Offset 0: affected vertices have only the root as common ancestor.
# Offset d: their lowest common ancestor is two levels above them.
# Offset 1: the affected vertices are siblings (paper's Lemma 10).
for d in (2,3,4,7):
    for h in (4,6,10,16,24):
        for j in range(1,d+1):
            for offset in (0,d,1):
                k = j*d**(h-1)-offset
                n,lo,hi,t = compare(d,h,k)
                verdict = "complete smaller" if lo>0 else "rival smaller" if hi<0 else "unresolved"
                label = "root" if offset==0 else "grandparent" if offset==d else "parent"
                stats[label,verdict] += 1
                if lo <= 0:
                    failures.append((d,h,k,n,lo,hi))
                if d==2 and j==2 and h in (6,16,24):
                    print("Delta=3", "h",h,"k",k,"n",n,"LCA",label,
                          "gap in [",lo,",",hi,"] /",10**8*n,flush=True)
print("Counts",sorted(stats.items()),"failures",failures[:5])

# Short, unscaled rational certificate for the previously closest
# n=316 comparison, obtained without high powers or rounded radii.
C,R = [quotient(2,6,63,r) for r in (False,True)]
xc,xr = [1]*len(C[0]),[1]*len(R[0])
for t in range(65):
    yc,yr = iterate(C,xc),iterate(R,xr)
    upper = max(Fraction(b,a) for a,b in zip(xc,yc))
    lower = min(Fraction(b,a) for a,b in zip(xr,yr))
    if upper < lower:
        print("n=316 certificate: power",t,"upper(C)",upper,"lower(R)",lower)
        break
    xc,xr = yc,yr
```
