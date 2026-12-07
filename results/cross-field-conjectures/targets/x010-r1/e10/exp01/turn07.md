```python
import sympy as S

r, s, t, z, y, A = S.symbols("r s t z y A", real=True)
a, b, m, Y, q, v = S.symbols("a b m Y q v", real=True)
R = S.Rational

def zero(x):
    assert S.factor(S.cancel(x)) == 0, x

def fg(k,z):
    if k == 1:
        return ((3-r)*z+2*r-3)/2, ((1-r)*z+2*r-1)/2
    return ((3*r-1)*z+1-2*r)/2, (3*(r-1)*z+3-2*r)/2

def D(k,z,y):
    f,g = fg(k,z)
    return S.expand(2*(y*f-z*g))

def X(k,z):
    return S.Matrix([z-1,k*z-2])

# Lower/upper admissible endpoint pairs are closed under coordinatewise
# min/max: D/(2y) increases with the opposite endpoint wherever g>=0.
# If an extremal corner is neither a vertex nor a tangency, its D is zero.
# Simultaneous zero cuts are just the two axis pairs (or the excluded apex).
for k,j in [(1,3),(3,1)]:
    f,g = fg(k,z)
    zero(D(k,z,Y)/(2*Y)-D(k,z,y)/(2*y)-z*g*(Y-y)/(y*Y))
    K = S.Matrix.hstack(X(k,z)-X(j,y),S.diag(1,r)*X(k,z)).det()
    zero(K-(1 if k==1 else -1)*D(k,z,y))
res = S.factor(S.resultant(D(1,s,t),D(3,t,s),t))
print("simultaneous-cut resultant in s:",res)
assert not S.factor(res/(s*(s-1)*(s-2))).has(s)
for ss,tt in [(0,0),(1,1),(2,R(2,3))]:
    zero(D(1,ss,t).subs(t,tt))
    zero(D(3,t,ss).subs(t,tt))
    print("D1 at s =",ss,":",S.factor(D(1,ss,t)))

# Moment feasibility on a box is a single upper reciprocal-chord bound,
# in addition to the two prescribed means lying inside their intervals.
def chord(l,h,m):
    return (l+h-m)/(l*h)
zero(chord(a,b,m)-1/m-(m-a)*(b-m)/(a*b*m))
zero(chord(a,b,m)-chord(a,Y,m)-(m-a)*(b-Y)/(a*b*Y))
zero(chord(a,b,m)-chord(y,b,m)-(b-m)*(y-a)/(a*b*y))
zero(chord(1,2,1+3*A)+chord(R(2,3),1,1-A)-2)

# At a singleton opposite hub y, cutting the bad end at an outer root q
# preserves moment feasibility.  These identities check the post-cut
# reciprocal gap at the new chord, using the known sign at the uncut end.
# The positive leading coefficient on rail 1 makes the constant term
# positive when both roots are positive. On rail 3 it is always negative.
for k,mean in [(1,4-3*y),(3,(4-y)/3)]:
    poly = S.Poly(D(k,z,y),z)
    aa,bb,dd = poly.all_coeffs()
    zero(aa*mean+bb+dd*(2-1/y))
    gap = dd*(chord(a,b,mean)-(2-1/y))
    lowterm = (b-mean)*D(k,a,y)/(a*(b-a))
    hiterm = (mean-a)*D(k,b,y)/(b*(b-a))
    zero(gap-lowterm-hiterm)
    print("singleton",k,"constant term",S.factor(dd),
          "axis signs", [S.factor(poly.eval(v)) for v in
                         ((1,2) if k==1 else (R(2,3),1))])
    # With a=q and D(q)=0 only the high term remains; with b=q
    # and D(q)=0 only the low term remains.
    zero((gap-hiterm).subs(a,q)-
         (b-mean)*poly.eval(q)/(q*(b-q)))
    zero((gap-lowterm).subs(b,q)-
         (mean-a)*poly.eval(q)/(q*(q-a)))

# At a lower/upper leaf cut, equality in both extremal inequalities
# forces every cross cable to use the particular opposite extremum,
# and every own-rail cable to vanish. In particular a leaf cut against
# a nonvertex normal tangency cannot carry mass: that tangency has g=0.
# A singleton hub at a nonvertex cut can therefore use only its one
# opposite neighbour, plus sites of zero cross marginal (tangencies).
for k in (1,3):
    f,g = fg(k,z)
    # One cross cable of weight J gives marginal y*J and tangent z*J.
    # Replacing its endpoint y by a trial lower/upper bound Y gives
    # the following exact discrepancy, all terms of the same sign.
    J = S.Symbol("J")
    zero(z*J-z*y*J/Y-z*J*(Y-y)/Y)
    T = S.solve(g,z)[0]
    print("normal tangency",k,S.factor(T),"f at tangency",S.factor(f.subs(z,T)))

# Compact reproducible numerical instance of the two moving leaf cuts.
rr=4
H=R(102,95)
X4=[X(1,R(5,9)),X(1,R(6,5)),X(3,R(2,3)),X(3,H)]
p=list(map(R,["324/6119","28795/73428","1440/6119","23465/73428"]))
js={(0,2):R(1296,6119),(1,3):R(547105,881136),(2,3):R(44460,177451)}
den=S.ilcm(*(vv.q for vv in [*p,*js.values()]))
for i,x in enumerate(X4):
    load=-p[i]*S.diag(1,rr)*x
    for (j,h),vv in js.items():
        if i==j: load+=vv*(x-X4[h])
        if i==h: load+=vv*(x-X4[j])
    assert load==S.zeros(2,1)
print("r=4 common normalization",den,"raw p",[den*a for a in p],
      "raw cables 13,24,34",[den*a for a in js.values()])
print("extremal cuts",*[S.factor(D(1,z,yy).subs(r,rr)) for yy in (R(2,3),H)])
print("reciprocal bound",S.factor(chord(R(5,9),R(6,5),1+3*A)+
                                  chord(R(2,3),H,1-A)-2))
print("symbolic envelope, endpoint trimming and exact design identities verified")
```
