```python
from fractions import Fraction as F
from itertools import product, combinations
from collections import Counter
import numpy as np
from scipy.optimize import linprog

# Mixed cut. Remove the adjacent terminals u,v from the left piece.
# The two exterior triples are (x,y,z) and (a,b,c). Reinsert u adjacent
# to x,a,v and v adjacent to y,b,u, and join z to c.
# Compute an exact fixed-exterior-law criterion, then test complementary
# five-cycle caps on the two exteriors. All masses are in eighths.
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def rat(xs):
    return [F(float(x)).limit_denominator(10**7) for x in xs]

def unit(predicate):
    return tuple(int(predicate(s)) for s in range(8))

one = (1,)*8
bit = [unit(lambda s,i=i: s>>i&1) for i in range(3)]
xy,xz,yz,tri = [unit(lambda s,m=m: s&m==m) for m in (3,5,6,7)]
zero = (0,)*8
E = [list(r+zero) for r in [one]+bit]+[list(zero+r) for r in [one]+bit]
d = [8,3,3,3]*2
B = [xy+zero,zero+xy,tri+tri,xz+xz,yz+yz]
b = [2,2,2,5,5]

def exact_max(c,E,d,B,b):
    r = linprog([-v for v in c], A_eq=E,b_eq=d,A_ub=B if B else None,
                b_ub=b if B else None,method="highs-ds")
    assert r.success,r.message
    x = rat(r.x)
    y = [-q for q in rat(r.eqlin.marginals)]
    z = [-q for q in rat(r.ineqlin.marginals)]
    assert min(x)>=0 and [dot(q,x) for q in E]==list(d)
    assert all(dot(q,x)<=v for q,v in zip(B,b)) and all(v>=0 for v in z)
    assert all(sum(y[i]*q[j] for i,q in enumerate(E))+
               sum(z[i]*q[j] for i,q in enumerate(B))>=v for j,v in enumerate(c))
    ans = dot(c,x)
    assert ans == dot(y,d)+dot(z,b)
    return ans

# There are three bins: u selected, v selected, neither; capacities 3,3,2.
# For one exterior law e let p_i be the mass of z in bin i, so sum p=3.
# In each z stratum, x forbids bin u, y forbids bin v. Assigning disjoint
# u and v masses is equivalent to the two singleton Hall inequalities and
# the union inequality. In the two strata together they give precisely
# these lower and upper bounds (constant, coefficients on e):
def aff(k=0,r=zero):
    return (k,*r)
def add(*fs):
    return tuple(map(sum,zip(*fs))) if fs else (0,)*9
def neg(f):
    return tuple(-v for v in f)
lo = [(aff(),add(aff(1),neg(aff(0,xz)))),
      (aff(),add(aff(1),neg(aff(0,yz)))),
      (aff(0,tri),)]
hi = [add(aff(3),neg(aff(0,xz))),add(aff(3),neg(aff(0,yz))),
      add(aff(2),neg(aff(0,xy)),aff(0,tri))]
caps = [3,3,2]
# Individual bin allocations exist iff |x intersect y|<=2: equivalently,
# two disjoint triples can be selected from the complements of x and y.
# Glue by routing the two masses of 3 through their respective bin intervals
# into capacities 3,3,2. After subtracting lower bounds, max-flow/min-cut
# says that for every subset K the sum of the two forced masses in K must
# be <= cap(K). Each side forces max(sum lo[K],3-sum hi[not K]).
worst = {}
nopt = 0
for mask in range(1,7):
    J = [i for i in range(3) if mask>>i&1]
    options = {add(*terms) for terms in product(*(lo[i] for i in J))}
    options.add(add(aff(3),*(neg(hi[i]) for i in range(3) if i not in J)))
    w = max(f[0]+g[0]+exact_max(f[1:]+g[1:],E,d,B,b) for f,g in product(options,repeat=2))
    nopt += len(options)**2
    assert w<=sum(caps[i] for i in J)
    worst[mask] = str(w)
print("fixed-exterior criterion: exact dual/primal optimizations",nopt,
      "worst forced masses by bin-subset bitmask",worst)
print("Necessary and sufficient: e_xy,h_ab<=2; e_111+h_111<=2;"
      " e_xz+h_ac<=5; e_yz+h_bc<=5. Necessity: triple mass must"
      " occupy the neither bin; bin u must contain at least one unit"
      " of z or c in total (other two bins have capacity 5), and likewise v.")

# Attach the three exterior terminals by matching edges to three consecutive
# vertices of C5. Consecutive cap ports are disjoint triples, so corresponding
# exterior overlaps are <=2. Each unit using all exterior terminals leaves
# only two adjacent cap vertices available (at most one selected). The
# five-cycle needs 15 vertex-units and otherwise supplies at most 2 per unit.
# Thus exterior triple mass <= 16-15=1. Verify all five bounds directly.
def cap(center):
    ends = sorted(set(range(3))-{center})
    order = [ends[0],center,ends[1]]
    cols = []
    for I in range(256):
        s,t = I&7,I>>3
        if any(t>>i&1 and t>>((i+1)%5)&1 for i in range(5)):
            continue
        if any(t>>i&1 and s>>j&1 for i,j in enumerate(order)):
            continue
        cols.append(I)
    eq = [[1]*len(cols)]+[[(I>>i)&1 for I in cols] for i in range(3)]
    ub = [[-((I>>i)&1) for I in cols] for i in range(3,8)]
    return [exact_max([r[I&7] for I in cols],eq,[8,3,3,3],ub,[-3]*5)
            for r in (xy,xz,yz,tri)]

L,R = cap(0),cap(1)
print("consecutive C5 cap: exact maxima (xy,xz,yz,triple)",L,R)
assert L[0]<=2 and R[0]<=2 and L[1]+R[1]<=5 and L[2]+R[2]<=5 and L[3]+R[3]<=2
print("Complementary C5 caps therefore eliminate every mixed cut in a"
      " vertex-minimal counterexample if the adjacent-terminal side has"
      " more than 5 vertices. Left exterior cap has |L|-2+5 vertices,"
      " right cap |R|+5. If x=z or y=z choose the other distinct vertex"
      " as cap center, so the two occurrences attach to nonadjacent cap"
      " ports. x=y is impossible by triangle-freeness.")

# Deal separately with possible small adjacent sides in a vertex-minimal
# counterexample (connected, minimum degree >=2). With <=5 vertices and
# three degree-two terminals the only such sides with a terminal edge are
# C4,C5. The right terminals here are independent. Find simple completions
# with fewer added vertices than the cycle that force an extendible law.
def assignments(n,edges):
    out=[]
    for I in range(1<<n):
        if not any((I>>i)&(I>>j)&1 for i,j in edges):
            out.append(I)
    return out

from itertools import permutations
import sympy as sp

forms=((-1,1,1,1,2),(3,-1,-1,0,-1),(3,-1,0,-1,-1),(0,1,0,0,0),
       (3,0,-1,-1,-1),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1))

def oracle(n,edges):
    Is=assignments(3+n,edges)
    eq=[[1]*len(Is)]+[[(I>>i)&1 for I in Is] for i in range(3+n)]
    rhs=[8]+[3]*(3+n)
    def support(c):
        obj=[sum(c[i]*int(I&7==m) for i,m in enumerate((3,5,6,7))) for I in Is]
        res=linprog([-v for v in obj],A_eq=eq,b_eq=rhs,method="highs-ds")
        assert res.success
        x=rat(res.x)
        y=[-q for q in rat(res.eqlin.marginals)]
        assert min(x)>=0 and [dot(q,x) for q in eq]==rhs
        assert all(dot(y,col)>=v for col,v in zip(zip(*eq),obj)) and dot(y,rhs)==dot(obj,x)
        return tuple(sum(q for I,q in zip(Is,x) if I&7==m) for m in (3,5,6,7))
    return support

def extend(cyc,T,h):
    S=[s for s in range(8) if h[s]]
    cols=[(s,I) for s in S for I in cyc if all(not(s>>i&1 and I>>t&1) for i,t in enumerate(T))]
    eq=[[int(s==m) for s,I in cols] for m in S]
    ub=[[-((I>>i)&1) for s,I in cols] for i in range(max(I for I in cyc).bit_length())]
    rhs=[h[m] for m in S]
    res=linprog(np.zeros(len(cols)),A_eq=eq,b_eq=list(map(float,rhs)),A_ub=ub,b_ub=[-3]*len(ub),
                method="highs-ds")
    if not res.success:
        assert res.status==2
        return False
    x=rat(res.x)
    assert min(x)>=0 and [dot(row,x) for row in eq]==rhs and max(dot(row,x) for row in ub)<=-3
    return True

# Get only necessary inequalities for each small tree; their vertex tests
# are conservative. Use exact support bounds for each retained inequality.
norms=[r for r in product((-1,0,1),repeat=4) if any(r)]
def outer(n,edges):
    sup=oracle(n,edges)
    keep=list(forms)
    for c in norms:
        A=np.array(keep,dtype=float)
        r=linprog([-v for v in c],A_ub=-A[:,1:],b_ub=A[:,0],bounds=(None,None),method="highs-ds")
        assert r.success
        v=dot(c,sup(c))
        if -r.fun>float(v)+1e-8:
            keep.append((v,*[-j for j in c]))
    out=set()
    for B0 in combinations(keep,4):
        M=sp.Matrix([r[1:] for r in B0])
        if M.det():
            x=tuple(map(F,M.inv()*sp.Matrix([-r[0] for r in B0])))
            if all(r[0]+dot(r[1:],x)>=0 for r in keep):
                out.add(tuple(r[0]+dot(r[1:],x) for r in forms))
    assert out
    return sorted(out)

cases={(4,(0,1,2)),(5,(0,1,2)),(5,(0,1,3))}
gadgets=[("one center",1,[(0,3),(1,3),(2,3)])]
for i,j in combinations(range(3),2):
    k=3-i-j
    gadgets.extend([(f"edge {i}{j}",0,[(i,j)]),
                    (f"path3 {i}{j}",2,[(i,3),(3,4),(4,j)]),
                    (f"tree {i}{j}|{k}",2,[(i,3),(j,3),(3,4),(4,k)])])
for mid in range(3):
    i,j=sorted(set(range(3))-{mid})
    gadgets.append((f"3-path center {mid}",3,[(i,3),(mid,4),(j,5),(3,4),(4,5)]))
for name,n,edges0 in gadgets:
    if not cases:
        break
    H=outer(n,edges0)
    for m,T in sorted(cases):
        cyc=assignments(m,[(i,(i+1)%m) for i in range(m)])
        if all(extend(cyc,T,h) for h in H):
            print("small cycle certified",m,T,"completion",name,"added",n,
                  "exact outer-law vertex witnesses",len(H))
            cases.remove((m,T))
print("small mixed cases remaining under this sufficient single-completion test",sorted(cases))
```
