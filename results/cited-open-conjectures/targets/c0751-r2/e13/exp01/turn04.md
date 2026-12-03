```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
import sympy as sp

# In the all-double branch, examine the largest surviving affine
# component from turn 3: a six-site level A. The other levels have
# sizes (2,1,1,1,1) or (2,2,2). Thus at most three of the 15 edges of
# A can lack an internal mate, and their number is odd. Enumerate the
# actual parallelism patterns, including the requirement of no extra
# coincidences. This test is invariant under relabeling the six sites.
E = tuple(combinations(range(6), 2))
ei = {e:i for i,e in enumerate(E)}
disjoint = [[j for j in range(i+1,15) if not set(E[i]) & set(E[j])]
            for i in range(15)]
actions = [tuple(ei[tuple(sorted((p[a],p[b])))] for a,b in E)
           for p in permutations(range(6))]

def matchings(mask, singles, mate):
    if not mask:
        if not singles:
            yield tuple(mate)
        return
    if mask.bit_count() < singles:
        return
    i = (mask & -mask).bit_length()-1
    rest = mask ^ (1<<i)
    if singles:
        mate[i] = i
        yield from matchings(rest, singles-1, mate)
    for j in disjoint[i]:
        if rest >> j & 1:
            mate[i],mate[j] = j,i
            yield from matchings(rest ^ (1<<j), singles, mate)

def orbit(m):
    ret = set()
    for a in actions:
        v = [0]*15
        for i,j in enumerate(m):
            v[a[i]] = a[j]
        ret.add(tuple(v))
    return ret

# Use brackets B_ij=det(p_i-p_0,p_j-p_0), 1<=i<j<=5.
# Parallelism between any two edges is LINEAR in the ten B_ij.
# The five Pluecker quadrics impose rank <=2, and B_12=1 fixes scale.
# Every point of this chart gives genuine affine coordinates over its
# field: take p_1=(1,0), p_2=(0,1), p_j=(-B_2j,B_1j).
Bkeys = tuple(combinations(range(1,6),2))
bi = {k:i for i,k in enumerate(Bkeys)}
def wedge(e,f):
    v=[0]*10
    for i,sgn in ((e[1],1),(e[0],-1)):
        for j,t in ((f[1],1),(f[0],-1)):
            if i and j and i!=j:
                v[bi[min(i,j),max(i,j)]] += sgn*t*(1 if i<j else -1)
    return tuple(v)

forms = {(i,j):wedge(E[i],E[j]) for i,j in combinations(range(15),2)}
z = sp.symbols('z0:10')
def normalized_polys(m):
    must = [(i,j) for i,j in enumerate(m) if i<j]
    R=sp.Matrix([list(forms[e])+[0] for e in must]+[[1]+[0]*9+[1]])
    R,piv=R.rref()
    if 10 in piv:
        return None
    free=[j for j in range(10) if j not in piv]
    zz=z[:len(free)]
    b=[None]*10
    for k,j in enumerate(free):
        b[j]=zz[k]
    for k,j in enumerate(piv):
        b[j]=R[k,10]-sum(R[k,i]*b[i] for i in free)
    avoid=set()
    for (i,j),v in forms.items():
        if m[i]==j:
            continue
        t=sum(c*w for c,w in zip(v,b) if c)
        if t==0:
            return None
        if not zz or not sp.sympify(t).free_symbols:
            continue
        avoid.add(sp.Poly(t,*zz,domain=sp.QQ).monic().as_expr())
    Q=[]
    for i,j,k,l in combinations(range(1,6),4):
        t=b[bi[i,j]]*b[bi[k,l]]-b[bi[i,k]]*b[bi[j,l]]+b[bi[i,l]]*b[bi[j,k]]
        t=sp.expand(t)
        if t!=0:
            Q.append(t)
    return zz,b,Q,avoid

def complex_test(m):
    data=normalized_polys(m)
    if data is None:
        return 'linear exclusion',None
    zz,b,Q,avoid=data
    if not zz:
        return ('Pluecker exclusion',None) if Q else ('rational realization',tuple(b))
    G=sp.groebner(Q,*zz,order='grevlex',domain=sp.QQ)
    if G.contains(sp.S.One):
        return 'Pluecker exclusion',None
    # In the zero-dimensional case multiply the forbidden forms in the
    # quotient ring. A nilpotent product certifies that *every* solution
    # has a forbidden determinant zero. At each step scale by a nonzero
    # rational for efficiency. For positive dimension use exact
    # successive ideal saturations rather than a heuristic degree cap.
    if G.is_zero_dimensional:
        t=sp.S.One
        for a in sorted(avoid,key=sp.default_sort_key):
            t=G.reduce(sp.expand(t*a))[1]
            if t==0:
                return 'strict-determinant exclusion',None
            t=sp.Poly(t,*zz,domain=sp.QQ).monic().as_expr()
        # A nonempty zero-dimensional linear section of the Grassmannian
        # is typically tiny. Compute its actual quotient dimension.
        lm=[tuple(p.LM(order=G.order).exponents) for p in G.polys]
        todo=[(0,)*len(zz)]
        std=set(todo)
        while todo:
            u=todo.pop()
            for i in range(len(zz)):
                v=tuple(a+int(j==i) for j,a in enumerate(u))
                if v not in std and not any(all(a<=b for a,b in zip(w,v)) for w in lm):
                    todo.append(v);std.add(v)
        k=1
        while k<len(std):
            t=G.reduce(sp.expand(t*t))[1]
            if t==0:
                return 'strict-determinant exclusion',None
            t=sp.Poly(t,*zz,domain=sp.QQ).monic().as_expr()
            k*=2
        # Try rational coordinates first. If the ideal does not split
        # rationally, keep the pattern as complex-only unless a real
        # point has been certified.
        L=G.fglm('lex')
        sols=sp.solve_poly_system([p.as_expr() for p in L.polys],*zz,strict=False) or []
        for sol in sols:
            if not all(s.is_Rational for s in sol):
                continue
            sub=dict(zip(zz,sol))
            if all(a.subs(sub)!=0 for a in avoid):
                return 'rational realization',tuple(sp.sympify(v).subs(sub) for v in b)
        return 'complex survivor, finite',None
    u=sp.Dummy('inverse')
    eq=[p.as_expr() for p in G.polys]
    for a in sorted(avoid,key=sp.default_sort_key):
        if not eq:
            break
        L=sp.groebner(eq+[1-u*a],u,*zz,order='lex',domain=sp.QQ)
        if L.contains(sp.S.One):
            return 'strict-determinant exclusion',None
        eq=[p.as_expr() for p in L.polys if not p.as_expr().has(u)]
    return 'complex survivor, positive dimensional',None

for ns in (1,3):
    allm=set(matchings((1<<15)-1,ns,[0]*15))
    total=len(allm)
    reps=[]
    while allm:
        m=min(allm)
        o=orbit(m)
        assert o<=allm
        allm.difference_update(o)
        reps.append((m,len(o)))
    print("six sites, singleton internal colors",ns,"labeled",total,
          "S6 orbits",len(reps),flush=True)
    stats=Counter()
    samples={}
    for m,w in reps:
        status,b=complex_test(m)
        stats[status,'orbits']+=1
        stats[status,'labeled']+=w
        if status not in samples and 'exclusion' not in status:
            pairs=[(E[i],E[j]) for i,j in enumerate(m) if i<j]
            pts=None
            if b is not None:
                pts=[(0,0),(1,0),(0,1)]+[(-b[bi[2,j]],b[bi[1,j]]) for j in (3,4,5)]
                def det(i,j):
                    a,c=E[i];d,e=E[j]
                    x,y=pts[a];X,Y=pts[c];u,v=pts[d];U,V=pts[e]
                    return (X-x)*(V-v)-(Y-y)*(U-u)
                assert all((det(i,j)==0)==(m[i]==j) for i,j in combinations(range(15),2))
            samples[status]=(pairs,pts)
    print("exact algebraic outcomes (orbits, labeled):",
          {s:(stats[s,'orbits'],stats[s,'labeled']) for s,k in stats},flush=True)
    print("sample internal matchings and rational coordinates if certified:",samples,flush=True)
```
