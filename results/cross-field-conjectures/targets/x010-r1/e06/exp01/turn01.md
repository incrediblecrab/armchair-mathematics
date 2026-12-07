```python
import itertools as it
import numpy as np
import sympy as s
from scipy.optimize import linprog

Q = s.Rational
C = Q(9502, 7651)
V = [(-3,-2), (6,-2), (Q(5,28),Q(51,56)), (-Q(5,32),Q(27,32))]
V = [tuple(map(s.sympify,x)) for x in V]
def sub(x,y): return (x[0]-y[0], x[1]-y[1])
def det(x,y): return x[0]*y[1]-x[1]*y[0]
def K(h,x): return det(sub(x,h),(x[0],3*x[1]))
def side(k): return V[k], V[(k+1)%4]
t = s.symbols('t',real=True)
S = set(V)
for k in range(4):
    a,b = side(k)
    d = sub(b,a)
    x = tuple(a[i]+t*d[i] for i in range(2))
    for f in [*x, det(d,(x[0],3*x[1])), *(K(h,x) for h in V)]:
        f = s.Poly(f,t)
        if f.degree() > 0:
            for z in s.solve(f.as_expr(),t):
                if z.is_real and 0 <= z <= 1:
                    S.add(tuple(s.simplify(e.subs(t,z)) for e in x))
S = V + sorted(S-set(V),key=lambda x: tuple(map(float,x)))
print("dictionary",list(enumerate(S)))
assert len(S)==16
X = np.array(S,dtype=float)
n = len(S)
E = list(it.combinations(range(n),2))
m = n+len(E)+1
D = np.zeros((2*n+1,m))
D[-1,:n] = 1
for i in range(n): D[2*i:2*i+2,i] = -X[i]*[1,3]
for k,(i,j) in enumerate(E,n):
    D[2*i:2*i+2,k] = X[i]-X[j]
    D[2*j:2*j+2,k] = X[j]-X[i]
G = np.zeros((2,m))
G[:,:n] = -(X**2).T
G[:,-1] = 1
sol = linprog(-np.eye(1,m,m-1)[0],A_ub=G,b_ub=[0,0],A_eq=D,
              b_eq=[0]*(2*n)+[1],bounds=(0,None),method="highs-ds")
assert sol.success
I = [i for i in range(n) if sol.x[i]>1e-8]
J = [e for k,e in enumerate(E,n) if sol.x[k]>1e-8]
active = sorted(set(I)|set(it.chain.from_iterable(J)))
pvar = s.symbols("p:"+str(len(I)))
jvar = s.symbols("j:"+str(len(J)))
p = dict(zip(I,pvar))
j = dict(zip(J,jvar))
eq = [sum(p.values())-1]
for i in active:
    for a,rate in enumerate([1,3]):
        eq.append(sum(w*(S[i][a]-S[l if i==k else k][a])
                      for (k,l),w in j.items() if i in (k,l))
                  -p.get(i,0)*rate*S[i][a])
eq.extend(sum(p[i]*S[i][a]**2 for i in I)-C for a in [0,1])
r = s.linsolve(eq,pvar+jvar)
assert len(r)==1
r = dict(zip(pvar+jvar,next(iter(r))))
assert all(s.simplify(z.subs(r))==0 for z in eq)
p = {i:s.factor(w.subs(r)) for i,w in p.items()}
j = {e:s.factor(w.subs(r)) for e,w in j.items()}
assert all(w>0 for w in [*p.values(),*j.values()])
for i in set(active)-set(I):
    N = {a if b==i else b:w for (a,b),w in j.items() if i in (a,b)}
    total = sum(N.values())
    j = {e:w for e,w in j.items() if i not in e}
    for a,b in it.combinations(sorted(N),2):
        j[a,b] = s.factor(j.get((a,b),0)+N[a]*N[b]/total)
print("exact A=B",C,"masses",p,"cables",j)

H = []
for h in range(4):
    a = S[h]
    used = []
    for k,x in enumerate(S):
        if k==h: continue
        d = sub(x,a)
        z = [s.sign(s.simplify(det(d,sub(y,a)))) for y in S]
        if 1 not in z or -1 not in z or z in used: continue
        used.append(z)
        if any(z[i]*z[l]<=0 and
               s.simplify(det(sub(S[i],a),sub(S[l],a)))!=0 for i,l in j):
            continue
        H.append((h,k))
print("surviving rays (center,target)",H,flush=True)

# Find a sparse field, using the two incident quadratic traces separately.
# The affine symmetric part vanishes: the positive cables span two directions.
assert any(s.simplify(det(sub(S[a],S[b]),sub(S[c],S[d])))!=0
           for (a,b),(c,d) in it.combinations(j,2))
seg = [(X[k],X[(k+1)%4]) for k in range(4)] + [(X[h],X[k]) for h,k in H]
def cross(a,b): return a[0]*b[1]-a[1]*b[0]
rows, rhs, labels = [], [], []
for i,(a,b) in enumerate(seg):
    d = b-a
    ts = [0.,1.]
    for o,e in seg:
        f = e-o
        den = cross(d,f)
        if abs(den)<1e-12: continue
        u,v = cross(o-a,f)/den,cross(o-a,d)/den
        if 0<u<1 and -1e-10<=v<=1+1e-10: ts.append(u)
    ts = sorted(set(round(z,13) for z in ts))
    for l,r_ in zip(ts,ts[1:]):
        mid = a+(l+r_)/2*d
        for sign in ([1] if i<4 else [-1,1]):
            normal = sign*np.array([-d[1],d[0]])
            on = []
            for h,k in H:
                direction=X[k]-X[h]
                val=cross(direction,mid-X[h])
                on.append(val>0 if abs(val)>1e-11 else cross(direction,normal)>0)
            for u in np.linspace(l,r_,9):
                x,y = a+u*d
                rows.append([x*x-y*y,x,3*y,2*x*y]+
                            [(2*x*y-3*X[h,0]*y+x*X[h,1]) if flag else 0.
                             for (h,k),flag in zip(H,on)]+[-1])
                rhs.append(-y*y)
                labels.append((i,l,r_,sign,u))
bounds = [(0,1)]+[(None,None)]*3+[(0,None)]*len(H)+[(None,None)]
fit = linprog([0]*(4+len(H))+[1],A_ub=rows,b_ub=rhs,bounds=bounds,method="highs-ds")
assert fit.success
print("sampled class optimum",fit.fun,"target",float(C))
if fit.fun <= float(C)+1e-9:
    fit2 = linprog([0]*4+[1]*len(H)+[0],A_ub=rows,b_ub=rhs,
                   bounds=bounds[:-1]+[(float(C),float(C))],method="highs-ds")
    if fit2.success: fit=fit2
print("alpha,cx,cy,omega",fit.x[:4].tolist())
print("positive hinges",[(H[k],v) for k,v in enumerate(fit.x[4:-1]) if v>1e-9])
print("nonzero sample duals",[(labels[k],round(v,10)) for k,v in
      enumerate(fit.ineqlin.marginals) if abs(v)>1e-8][:40])
```
