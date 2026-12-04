```python
import sympy as S
from itertools import product

z, q, t = S.symbols("z q t", real=True)
R = S.Rational
F = S.factor
k = 1 + z**2
rho = (2 + z)/(z*(1 - 2*z))
rails = {"U": 1-q/2, "L": -R(3,2)-q}

# Unit affine extensions: x_i+s(x_j-x_i), -1 <= s <= 2.
# In the original e-coordinate this is -3 <= q <= 3 on either rail.
def X(e, f):
    return S.Matrix([e+z*f, f-z*e])
lines = {a:X(q,f) for a,f in rails.items()}
vertices = {a+str(b):x.subs(q,b) for a,x in lines.items() for b in (-3,3)}
def zero(v):
    assert all(F(a)==0 for a in v)
def positive(v, strict=True):
    # z=1/(4+t) maps 0<z<=1/4 onto t>=0, including m=4.
    n,d = S.fraction(S.cancel(v.subs(z,1/(4+t))))
    if d.subs(t,0)<0:
        n,d = -n,-d
    for p,st in ((n,strict),(d,True)):
        assert all(c>=0 for c in S.Poly(p,t).all_coeffs()), p
        assert p.subs(t,0)>0 if st else p.subs(t,0)>=0

p = [R(3,8),R(1,8),R(1,12),R(5,12)]
xs = [X(e,R(f,2)) for e,f in zip([-1,-1,1,1],[-1,3,-5,1])]
J = [F(sum(p[j]*xs[j][0] for j in range(i+1))/(xs[i][0]-xs[i+1][0]))
     for i in range(3)]
for j in J:
    positive(j)
for i in range(4):
    force = S.zeros(2,1)
    if i: force += J[i-1]*(xs[i]-xs[i-1])
    if i<3: force += J[i]*(xs[i]-xs[i+1])
    zero(force-p[i]*S.diag(1,rho)*xs[i])
assert sum(p)==1
zero([sum(p[i]*xs[i][a]**2 for i in range(4))-k for a in (0,1)])

# Exact basis: two axis contacts for max A, two more for balancing.
contacts = {}
membership = {}
for a,x in lines.items():
    for axis,component in (("H",1),("V",0)):
        qa = F(-x[component].subs(q,0)/x[component].diff(q))
        membership[a+axis] = qa
        positive(qa+3)
        positive(3-qa)
        contacts[a+axis] = x.subs(q,qa).applyfunc(F)
        assert contacts[a+axis][component]==0

def pair(axis,comp,rate):
    l,h = contacts["L"+axis][comp],contacts["U"+axis][comp]
    pl,ph = F(h/(h-l)),F(-l/(h-l))
    j = F(rate*pl*ph)
    for v in (pl,ph,j):
        positive(v)
    zero([pl+ph-1,j*(l-h)-pl*rate*l,j*(h-l)-ph*rate*h])
    return F(-l*h), (pl,ph,j)
A0,hbasis = pair("H",0,S.Integer(1))
B0,vbasis = pair("V",1,rho)
w = F(k/A0)
positive(w)
positive(1-w)
zero([w*A0-k,(1-w)*B0-k])
positive(A0-k)

# Exact dual: E[(h(u)-v)(v-l(u))] >= 0; Eu=Ev=Euv=0.
u,v = S.symbols("u v")
side = {}
for a,x in lines.items():
    slope = F(x[1].diff(q)/x[0].diff(q))
    side[a] = slope*u + contacts[a+"V"][1]
    zero([side[a].subs(u,x[0])-x[1]])
slack = (side["U"]-v)*(v-side["L"])
for x in vertices.values():
    for g in (side["U"]-v,v-side["L"]):
        positive(F(g.subs({u:x[0],v:x[1]})),False)
poly = S.Poly(slack,u,v)
zero([poly.coeff_monomial(1)-B0,
      poly.coeff_monomial(u**2)+B0/A0,
      poly.coeff_monomial(v**2)+1])
print("path J:", J)
print("active root parameters q:",membership)
print("max A, max B, weight on horizontal:",A0,B0,w)
print("m=4: rho, max A, max B, weight, capacity:",
      [F(y.subs(z,R(1,4))) for y in (rho,A0,B0,w,k)])
print("m=4 contacts:",{a:tuple(x.subs(z,R(1,4))) for a,x in contacts.items()})
print("all active basis signs certified on (0,1/4]")

# Isolate potential membership changes of the other rail roots as well.
# A root can enter/leave only at an endpoint, a degree drop, or a multiple root.
events = {}
records = {}
for a,x in lines.items():
    load = S.diag(1,rho)*x
    tests = {"T": S.det(S.Matrix.hstack(x.diff(q),load))}
    for name,h in vertices.items():
        tests[name] = S.det(S.Matrix.hstack(x-h,load))
    for name,g in tests.items():
        label = a+":"+name
        records[label] = []
        num = S.fraction(S.cancel(g))[0]
        assert num!=0
        for fac,mult in S.factor_list(num)[1]:
            P = S.Poly(fac,q)
            if P.degree()==0:
                possibilities = [fac]
            else:
                records[label].append(fac)
                possibilities = [P.LC(),fac.subs(q,-3),fac.subs(q,3),S.discriminant(fac,q)]
            for expr in possibilities:
                if expr==0:
                    continue
                for d,_ in S.factor_list(expr)[1]:
                    if not d.has(z):
                        continue
                    d = S.Poly(d,z).monic().as_expr()
                    events.setdefault(d,set()).add(label)
cuts = []
for d,labs in events.items():
    for (lo,hi),_ in S.polys.polytools.intervals(d,eps=R(1,10**11),inf=0,sup=R(1,4)):
        if hi>0 and lo<R(1,4):
            cuts.append((lo,hi,d,sorted(labs)))
cuts.sort()
print("interior membership event isolators:")
for lo,hi,d,labs in cuts:
    print((lo,hi), d, ",".join(labs))
print("root-count order:",list(records))
ends = [(S.S.Zero,S.S.Zero)] + [(lo,hi) for lo,hi,_,_ in cuts] + [(R(1,4),R(1,4))]
for (_,left),(right,_) in zip(ends,ends[1:]):
    assert left<right
    sample = (left+right)/2
    counts = [sum(S.Poly(f.subs(z,sample),q).count_roots(-3,3) for f in fs)
              for fs in records.values()]
    print("open cell between",left,right,":",counts)
```
