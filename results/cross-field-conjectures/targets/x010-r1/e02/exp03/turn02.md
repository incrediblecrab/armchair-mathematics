```python
import itertools
import sympy as s
Q = s.Rational
h = lambda u: (u+9)/6
l = lambda u: (u-7)/2
A, W = Q(207,13), Q(51,13)
wall = Q(101,81)
bmax = Q(28,3)
# With lower-right vertex at d=5+theta/3, its upper leaf solves
# 2*b**2-3*b-27*d=0. Use the root before exit and the vertex after.
def witness(a,d,b):
    f = Q(2,3)
    X = [s.Matrix([u,g(u)]) for u,g in [(f,l),(d,l),(a,h),(Q(0),h),(b,h)]]
    t0,t1 = 15-f,15-d
    p0 = (Q(774,13)-t1*Q(9,2))/(t0*(t0-t1))
    p1 = (Q(774,13)-t0*Q(9,2))/(t1*(t1-t0))
    M0,M1,M2 = 1-p0-p1,-f*p0-d*p1,A-f*f*p0-d*d*p1
    p2 = (M2-b*M1)/(a*(a-b))
    p4 = (M2-a*M1)/(b*(b-a))
    p = list(map(s.cancel,[p0,p1,p2,M0-p2-p4,p4]))
    F = [v*s.diag(1,3)*x for v,x in zip(p,X)]
    det = lambda x,y: x[0]*y[1]-x[1]*y[0]
    J = {}
    for i,j,k in [(3,0,2),(4,0,1),(2,0,1)]:
        e,g = X[i]-X[j],X[i]-X[k]
        B,C = s.cancel(det(F[i],g)/det(e,g)),s.cancel(det(e,F[i])/det(e,g))
        J[j,i],J[k,i] = B,C
        F[j] += B*e
        F[k] += C*g
        F[i] -= B*e+C*g
    J[0,1] = s.cancel(F[0][0]/(X[0][0]-X[1][0]))
    F[0] -= J[0,1]*(X[0]-X[1])
    F[1] += J[0,1]*(X[0]-X[1])
    assert all(s.cancel(v)==0 for z in F for v in z)
    assert all(s.cancel(sum(pi*fn(*x) for pi,x in zip(p,X))-val)==0
               for fn,val in [(lambda u,w:1,1),(lambda u,w:u*u,A),(lambda u,w:w*w,W)])
    return dict(list(zip(['p0','p1','p2','p3','p4'],p))+list(J.items()))

a,d,b = s.symbols('a d b')
Z = witness(a,d,b)
print("Cable that changes at the exit:",s.factor(Z[0,4]))
print("Wall:",wall,"d:",5+wall/3,"root:",bmax)
for aa in [Q(-11,3),-3-wall/3,Q(-10,3)]:
    z = {k:s.factor(v.subs({a:aa,d:5+wall/3,b:bmax})) for k,v in Z.items()}
    print("wall, left vertex",aa,": nonpositive entries",{k:v for k,v in z.items() if v<=0})
for th in [Q(1),Q(4,3),Q(2)]:
    dd=5+th/3
    bb=min(bmax,(3+s.sqrt(9+216*dd))/4)
    for aa in [Q(-11,3),-3-th/3]:
        z={k:s.factor(v.subs({a:aa,d:dd,b:bb})) for k,v in Z.items()}
        print("theta",th,"left",aa,"right contact",bb,
              "negative", [k for k,v in z.items() if s.sign(v)==-1],
              "zero", [k for k,v in z.items() if s.sign(v)==0])
# Check if the nonchanging entries have strictly positive polynomial
# certificates on a box containing BOTH branches, not just at samples.
def boxsign(expr,box):
    N,D = s.fraction(s.factor(expr))
    def polysign(P):
        for x,(lo,hi) in box.items():
            f=s.Poly(P,x)
            P=s.expand(sum(c*(lo+hi*x)**n*(1+x)**(f.degree()-n)
                           for (n,),c in f.terms()))
        signs=set(map(s.sign,s.Poly(P,*box).coeffs()))
        return 1 if signs=={1} else -1 if signs=={-1} else 0
    return polysign(N)*polysign(D)
box={a:(Q(-11,3),Q(-10,3)),d:(Q(16,3),Q(17,3)),b:(Q(9),Q(28,3))}
for k,v in Z.items():
    if k==(0,4): v=s.cancel(v/(27*d+3*b-2*b*b))
    print("box coefficient test",k,boxsign(v,box))
```
