```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from math import gcd

# Prove or disprove sign stability for *all* integer q>=2 by exact
# polynomial interpolation in q. Newton's basis binom(q-2,j) is
# nonnegative at every such integer, including below the degree.
def newton(vals):
    out=[]
    while vals:
        out.append(vals[0])
        vals=[y-x for x,y in zip(vals,vals[1:])]
    return out

def rows(q,sg,umax):
    h,k=q+1,q*q+1
    R=[(1,0,-k,0,0,0),(0,0,0,0,1,0),(0,0,0,0,0,1)]
    if umax:
        R += [(0,0,1,-1,0,0),(0,0,0,1,0,0),(0,0,1,0,0,-1),
              (0,1,-1,-q,0,0),(1,-h,0,q,-int(sg<0),0)]
    else:
        R += [(0,0,-1,1,0,0),(0,0,1,0,0,0),(0,0,0,1,0,-1),
              (0,1,0,-h,0,0),(1,-h,q,0,-int(sg<0),0)]
    if sg<0:
        R += [(0,0,1,0,-1,0),(0,1,0,-h,-1,0)]
    return R

def hom(q,sg,x):
    a,b,u,v,w,z=x
    t=sg*w
    h,k=q+1,q*q+1
    A,s=a+t,a-h*b
    def f(B): return B*(B-z)*(B-2*z)
    val=(A-z)*(A-2*z)*(A-3*z)-h*f(b+t)-h*(k-1)*f(b)
    for count,c,sc in [(1,u+t,s-q*t),(k-1,u,s+t),
                       (q*h*h,v,s),(q*h*(k-h),v,s+t)]:
        val-=count*c*(c-z)*(3*(sc-z)+2*q*(c+z))
    return val

def minor_tools(R):
    @lru_cache(None)
    def det(I,J):
        if not I: return 1
        return sum((-1)**n*R[I[0]][j]*det(I[1:],J[:n]+J[n+1:])
                   for n,j in enumerate(J) if R[I[0]][j])
    J=tuple(range(6))
    def cof(I):
        return tuple((-1)**j*det(I,J[:j]+J[j+1:]) for j in J)
    return lambda I:det(I,J),cof

def dot(x,y): return sum(a*b for a,b in zip(x,y))
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def polar_values(q,sg,rr):
    f=lru_cache(None)(lambda x:hom(q,sg,x))
    def p(x,y,z):
        return (f(add(add(x,y),z))-f(add(x,y))-f(add(y,z))
                -f(add(z,x))+f(x)+f(y)+f(z))
    return [p(x,y,z) for x,y,z in combinations_with_replacement(rr,3)]

def prove(q0,sg,umax):
    # The sum of row degrees in q is <=5 (one quadratic and at most
    # three linear rows); this bounds both 5- and 6-row minors.
    R=rows(q0,sg,umax)
    T=tuple(range(len(R)))
    six=list(combinations(T,6))
    vals=[]
    for q in range(q0,q0+7):
        d,_=minor_tools(rows(q,sg,umax))
        vals.append([d(I) for I in six])
    failures=[]
    for I,seq in zip(six,zip(*vals)):
        cs=newton(list(seq))
        assert cs[-1]==0
        if any(cs) and not (cs[0] and all(c*cs[0]>=0 for c in cs)):
            failures.append((I,cs))
    if failures:
        print("minor sign certificate failed",sg,umax,len(failures),failures[:2])
        return False

    # All ordered maximal minors keep their zero/nonzero status and
    # signs. Thus every feasible oriented 5-row intersection at q0
    # stays feasible and no new rays appear. Equal rays have identical
    # active-row sets at every q. Keep one polynomial cofactor per ray.
    _,cof=minor_tools(R)
    reps={}
    for I in combinations(T,5):
        x=cof(I)
        g=gcd(*x)
        if not g: continue
        vals=[dot(r,x) for r in R]
        assert any(vals)  # row configuration has full rank
        if min(vals)>=0: sign=1
        elif max(vals)<=0: sign=-1
        else: continue
        prim=tuple(sign*y//g for y in x)
        if prim not in reps or g<reps[prim][0]:
            reps[prim]=(g,I,sign)
    def generators(q):
        _,c=minor_tools(rows(q,sg,umax))
        return [tuple(s*y for y in c(I)) for g,I,s in reps.values()]
    # Each cofactor vector has degree <=5; hom is cubic in its vector
    # and its coefficient polynomials in q have degree <=5: bound 20.
    data=[polar_values(q,sg,generators(q)) for q in range(q0,q0+22)]
    fail=[]
    ident=0
    degree=0
    for i,seq in enumerate(zip(*data)):
        cs=newton(list(seq))
        assert not cs[-1]
        if min(cs)<0: fail.append((i,cs))
        if not any(cs): ident+=1
        else: degree=max(degree,max(j for j,c in enumerate(cs) if c))
    print("q0,sg,umax; minors,rays,triples,zero polynomials,max degree,failed:",
          q0,sg,umax,len(six),len(reps),len(data[0]),ident,degree,len(fail))
    if fail: print("first failed polarization",fail[0])
    return not fail

ok=all([prove(2,sg,m) for sg in (-1,1) for m in (False,True)])

# The missing lattice slice u=v=0: t>=0, b>=0, a>=(q+1)b.
# If b>=1 use z<=b, with four explicit generators. If b=0,
# V=a^2(a+3t); bigness implies a>=1, and
# P=binom(a-1,3)+t*binom(a-1,2)>=0.
def slice(q):
    h=q+1
    return [(1,0,0,0,0,0),(0,0,0,0,1,0),
            (h,1,0,0,0,0),(h,1,0,0,0,1)]
data=[polar_values(q,1,slice(q)) for q in range(2,12)]
cs=[newton(list(seq)) for seq in zip(*data)]
assert all(c[-1]==0 for c in cs)  # degree bound 3*1+5=8
print("u=v=0,b>=1: triples,identically zero,failed",
      len(cs),sum(not any(c) for c in cs),sum(min(c)<0 for c in cs))
print("ALL-q ALL-integral-pencil certificate passed:",ok and all(min(c)>=0 for c in cs))
```
