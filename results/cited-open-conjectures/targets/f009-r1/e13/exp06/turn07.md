```python
from itertools import combinations
from functools import reduce
from fractions import Fraction as F
from math import gcd, lcm

def diff(x,y):
    return tuple(a-b for a,b in zip(x,y))

def feasible(rows):
    # All rows are affine expressions >=0, or >0 when strict.
    while True:
        keep = {}
        for v,s in rows:
            den = reduce(lcm,(F(z).denominator for z in v),1)
            w = tuple(int(den*z) for z in v)
            g = reduce(gcd,map(abs,w),0) or 1
            w = tuple(z//g for z in w)
            if not any(w[:-1]):
                if w[-1]<0 or (w[-1]==0 and s): return False
                continue
            keep[w] = keep.get(w,False) or s
        if not keep: return True
        n = len(next(iter(keep)))-1
        i = min(range(n),key=lambda j:sum(w[j]>0 for w in keep)*sum(w[j]<0 for w in keep))
        pos = [(w,s) for w,s in keep.items() if w[i]>0]
        neg = [(w,s) for w,s in keep.items() if w[i]<0]
        drop = lambda w: w[:i]+w[i+1:]
        rows = [(drop(w),s) for w,s in keep.items() if w[i]==0]
        for u,s in pos:
            for v,t in neg:
                rows.append((drop(tuple(u[i]*b-v[i]*a for a,b in zip(u,v))),s or t))

# All upper heights divided by d=q-p. Singleton, adjacent, diagonal
# heights are now 0, s, s+1. A reflection fixes coordinate 0.
fixed = [(0,0,0,0,0,0),(1,0,0,0,0,0),(1,2,2,0,1,0),
         (0,2,0,1,0,1),(0,0,2,1,0,0)]
moving = [(0,1,0,0,0,0),(0,0,1,0,0,0),(1,1,0,1,0,0),
          (1,0,1,1,0,1),(0,1,1,1,0,1)]
# Omitted moving score b+c+s is strictly dominated by b+c+s+1.
cone = [((0,0,0,1,0,0),False),((0,0,0,-4,1,-2),False),
        ((0,0,0,-5,2,-6),False)]
for i,j in combinations(range(5),2):
    rows = cone+[(diff(moving[j],moving[i]),False)]
    rows += [(diff(moving[i],v),False) for v in moving]
    rows += [(diff(moving[i],v),True) for v in fixed]
    assert not feasible(rows)
print("On the admissible cone: all 10 reflection-orbit tie systems infeasible.")
# On rotation-invariant supports the singleton and both pair barycenters
# are below the empty-to-full chord: test k<0 and 2*k<5*(s+1).
for v in [(0,0,0,0,-1,0),(0,0,0,5,-2,5)]:
    assert not feasible(cone+[(v,True)])
print("On the admissible cone: rotation obstruction systems infeasible.")

# Explicit exposing functionals for each violated inequality. Expressions
# below have coefficient order (s,k,e,constant); e is chosen in an open interval.
O=(0,0,0,0); one=(0,0,0,1); s=(1,0,0,0); k=(0,1,0,0); e=(0,0,1,0)
def lin(*terms):
    return tuple(sum(F(f)*v[i] for f,v in terms) for i in range(4))
subsets = [(),tuple(range(5))]+[(i,) for i in range(5)]+list(combinations(range(5),2))
def height(U):
    if len(U)==5: return k
    if len(U)!=2: return O
    return s if (U[1]-U[0])%5 in (1,4) else lin((1,s),(1,one))
def check(name,rows,weights,restrict,target):
    assert feasible(rows)
    score = {U:lin((1,height(U)),*((1,weights[i]) for i in U))
             for U in subsets if restrict(U)}
    top = score[target[0]]
    assert all(score[U]==top for U in target)
    for U,v in score.items():
        if U not in target:
            assert not feasible(rows+[(diff(v,top),False)]),(name,U)
    assert all(tuple(sorted((-i)%5 for i in U))!=U for U in target)
    print(name, "exposed words", target)
# s<0: restrict first to x1=x4=0; choose max(0,-s-1)<e<-s.
a=lin((-1,s),(-1,one))
check("s<0",[(lin((-1,s)),True),(e,True),(lin((1,e),(1,s),(1,one)),True),
             (lin((-1,s),(-1,e)),True)],(a,O,e,e,O),
      lambda U:1 not in U and 4 not in U,[(2,),(3,),(0,2),(0,3)])
# k<4s+2: restrict to x0=1; choose 0<3e<4s+2-k.
b=lin((-1,s),(1,e)); c=lin((1,b),(-1,one))
check("k<4s+2",[(e,True),(lin((4,s),(2,one),(-1,k),(-3,e)),True)],
      (O,b,c,c,b),lambda U:0 in U,[(0,i) for i in range(1,5)])
# s>=0, 2k<5s+6: choose 0<e<1 with 4e<5s+6-2k.
b=lin((F(-1,2),s),(-1,one),(1,e)); c=lin((F(-1,2),s))
check("s>=0, 2k<5s+6",[(s,False),(e,True),(diff(one,e),True),
                        (lin((5,s),(6,one),(-2,k),(-4,e)),True)],
      (b,b,c,c,b),lambda U:True,[(0,2),(0,3),(1,3),(2,4)])

# Complete vertical audit, independent of all four heights.
# Projection: 0<=x_i<=1 and sum(x)-3*x_i<=2, for each i.
full=frozenset(subsets)
faces={full}
for i in range(5):
    for pred in [lambda U:i in U,lambda U:i not in U,
                 lambda U:len(U)-3*int(i in U)==2]:
        f=frozenset(U for U in full if pred(U))
        faces.update({Q&f for Q in faces})
perms=[tuple((a+j*i)%5 for i in range(5)) for j in (1,-1) for a in range(5)]
def image(U,g): return tuple(sorted(g[i] for i in U))
seen=set(); n=0
for Q in faces:
    # Each endpoint column contributes two vertices. Three or more
    # vertices is equivalent to face dimension >1.
    if len(Q)+int(() in Q)+int(tuple(range(5)) in Q)<3 or Q in seen: continue
    stab=[]
    for g in perms:
        T=frozenset(image(U,g) for U in Q)
        seen.add(T)
        if T==Q: stab.append(g)
    assert any(all(image(U,g)==U for g in stab) for U in Q)
    n+=1
print("Vertical faces of dimension >1 (including P):",len(seen),"in",n,"orbits; all pass.")
```
