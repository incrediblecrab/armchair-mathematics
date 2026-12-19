```python
from itertools import combinations
from functools import cache
from collections import defaultdict
from fractions import Fraction
import sympy as sp

T = ((0,2),(2,4),(0,4),(4,6),(6,8),(4,8),(0,8),(8,10))
A, B = (2,8), (4,7)
a,b,c,e,k,f,g,z = xs = sp.symbols("a b c e k f g z")
t, v = a*f/(g*b), e/f
A0, B0 = g*b/c, f/k
AA, BB = A0*(1+t), B0*(1+v)

def cross(p,q):
    i,j = p
    h,l = q
    return i<h<j<l or h<i<l<j

@cache
def P(i,j):
    if i>j:
        return P(j,i)
    if j-i in (1,10):
        return sp.Integer(1)
    if (i,j) in T:
        return xs[T.index((i,j))]
    h,l = next(d for d in T if cross(d,(i,j)))
    return sp.cancel((P(i,h)*P(j,l)+P(i,l)*P(j,h))/P(h,l))

X,Y,Z,U,V,W = sp.symbols("X Y Z U V W")
outer = {
    (1,8): (g/a, 1+X),
    (0,9): (1/z, 1+Z),
    (1,9): (1/g, 1+Y*(1+X)*(1+Z)),
    (1,10): (z/g, 1+Y*(1+X)),
    (2,10): (a*z/g, 1+X*Y),
    (2,9): (a/g, 1+X*Y*(1+Z)),
}
middle = {(3,8):(f/b,1+U), (2,7):(b/f,1+U*V),
          (3,7):(1/f,1+V*(1+U))}
inner = {(5,7):(1/e,1+W)}
active = outer | middle | inner
assert set(active) == {p for p in combinations(range(11),2)
                       if p[1]-p[0] not in (1,10) and p not in T+(A,B)
                       and not cross(p,A) and not cross(p,B)}
assert sp.cancel(AA-P(*A)) == sp.cancel(BB-P(*B)) == 0
sub = {X:AA/g, Y:g/(a*z), Z:g, U:AA/f, V:BB*f/b, W:BB}
for d,(pref,F) in active.items():
    assert sp.cancel(pref*F.subs(sub)-P(*d)) == 0

# Strip anchor binomials from X,U and V,W respectively. Are the resulting
# six monomials, together with t,v, a whole integer exponent basis?
basis = (t,v,A0/g,g/(a*z),g,A0/f,B0*f/b,B0)
L = sp.Matrix([[F.as_powers_dict().get(x,0) for F in basis] for x in xs])
assert abs(L.det()) == 1
directions = [tuple(map(int,L.inv()[:,j])) for j in range(8)]
print("basis determinant",L.det(),"directions (i,h,x,y,z,u,v,w)",flush=True)
for diag,d in zip(T,directions):
    i,h,x,y,zz,u,vv,w = d
    print(diag,d,"binomial (top,bottom) slopes:",(x+u,i),(vv+w,h))
    for top,bottom in ((x+u,i),(vv+w,h)):
        assert top == 0 or (abs(top)==1 and bottom==0)

# In this basis a finite Laurent coefficient, after the prefactor shift, is
# [X^x Y^y Z^z]O [U^u V^vv]J binom(power57,w)
#     * binom(r+x+u,i) * binom(s+vv+w,h).
# Test the two remaining local coefficient arrays in *exactly* the line
# directions induced by the original seed, not all arbitrary directions.
def local(name, region, symbols, start, cap):
    unit = tuple(64**i for i in range(len(symbols)))
    def pack(a):
        return sum(i*b for i,b in zip(a,unit))
    steps = set()
    for d in directions:
        s = d[start:start+len(unit)]
        if any(s):
            steps.add(s if next(i for i in s if i)>0 else tuple(-i for i in s))
    st = []
    for s in sorted(steps):
        pivot = next(i for i,b in enumerate(s) if b == 1)
        st.append((s,pack(s),unit[pivot]))
    arcs = sorted(region)
    polys = [[(pack(p),int(b)) for p,b in sp.Poly(region[d][1],*symbols).terms()]
             for d in arcs]
    def multiply(F, G):
        ans = defaultdict(int)
        for q,a in F.items():
            for n,b in G:
                ans[q+n] += a*b
        return ans
    counts = [0]*(cap+1)
    lines = [0]*len(st)
    centers = [0]*len(st)
    best = [None]*len(st)
    def visit(N,F):
        counts[len(N)] += 1
        for n,(s,ds,pivot) in enumerate(st):
            # The first/last positions and cardinality detect gaps of any size.
            ends = {}
            for p,b in F.items():
                q = (p//pivot)%64
                key = p-q*ds
                if key not in ends:
                    ends[key] = [q,q,1]
                else:
                    triple = ends[key]
                    if q<triple[0]: triple[0]=q
                    if q>triple[1]: triple[1]=q
                    triple[2] += 1
                left,right = F.get(p-ds,0),F.get(p+ds,0)
                if left and right:
                    centers[n] += 1
                    ll,rr = b*b,left*right
                    old = best[n]
                    if old is None or ll*old[1]<rr*old[0]:
                        best[n] = (ll,rr,N,tuple((p//u)%64 for u in unit),
                                   (left,b,right))
                    if ll<rr:
                        print("LOCAL LC LEAD; requires a full finite slice",
                              name,N,s,best[n],flush=True)
                        raise SystemExit
            lines[n] += len(ends)
            if any(hi-lo+1 != size for lo,hi,size in ends.values()):
                print("LOCAL GAP LEAD; requires a full finite slice",name,N,s,
                      next(item for item in ends.items()
                           if item[1][1]-item[1][0]+1 != item[1][2]),flush=True)
                raise SystemExit
        if len(N)<cap:
            for i in range(arcs.index(N[-1]) if N else 0,len(arcs)):
                d = arcs[i]
                if all(not cross(d,o) for o in N):
                    visit(N+(d,),multiply(F,polys[i]))
    visit((),{0:1})
    print(name,"degree cap",cap,"counts",counts,flush=True)
    for (s,_,_),l,c,bestrow in zip(st,lines,centers,best):
        print(name,"step",s,"lines",l,"centers",c,"minimum and example",
              (str(Fraction(*bestrow[:2])),bestrow[2:]) if bestrow else None,
              flush=True)

local("outer",outer,(X,Y,Z),2,16)
local("middle",middle,(U,V),5,16)
```
