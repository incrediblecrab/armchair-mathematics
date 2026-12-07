```python
import sympy as s

Q = s.Rational
C = Q(9502,7651)
u,v,t = s.symbols("u v t", real=True)
a,cx,cy,w,b3,b2 = z = s.symbols("alpha cx cy omega b3 b2")
X = {0:(-3,-2), 1:(6,-2), 2:(Q(5,28),Q(51,56)),
     3:(-Q(5,32),Q(27,32)), 4:(-Q(3,2),-Q(1,2)),
     8:(-Q(30,101),-2), 9:(0,-2), 11:(Q(60,173),-2),
     15:(3,-Q(1,2))}
X = {i:tuple(map(s.sympify,p)) for i,p in X.items()}
def at(f,i):
    return s.expand(f.subs(dict(zip((u,v),X[i]))))
def K(i):
    h,k = X[i]
    return 2*u*v-3*h*v+k*u

F0 = a*u*u+(1-a)*v*v+cx*u+3*cy*v+2*w*u*v
FM = F0+b3*K(3)
FR = FM+b2*K(2)
eq = []
for f,side in [(F0,1+u),(FR,1-u/2)]:
    eq += s.Poly((f-C).subs(v,side),u).all_coeffs()
eq += [at(F0,8)-C, at(FM,2)-C]
ans = list(s.linsolve(eq,z))
assert len(ans)==1 and all(x.is_Rational for x in ans[0]), ans
r = dict(zip(z,ans[0]))
print("exact field coefficients:",r)
assert 0<=r[a]<=1 and r[b2]>0 and r[b3]>0
F0,FM,FR = [s.expand(f.subs(r)) for f in (F0,FM,FR)]

def edge_max(f,i,j):
    x,y = X[i],X[j]
    g = s.Poly(f.subs({u:x[0]+t*(y[0]-x[0]),v:x[1]+t*(y[1]-x[1])}),t)
    pts = [s.S.Zero,s.S.One]
    if g.degree()==2:
        t0 = -g.nth(1)/(2*g.nth(2))
        if 0<t0<1: pts.append(t0)
    return max(g.eval(t0) for t0 in pts), pts[2:]

# Try merging both rays at vertex 2, then try rational splits if needed.
for beta in [0,r[b2],r[b2]/2,r[b2]/3,Q(19,100)]:
    if not 0<=beta<=r[b2]: continue
    if beta==0:
        cells = [(F0,[0,8,3]),(FM,[8,11,2,3]),(FR,[11,1,2])]
    elif beta==r[b2]:
        cells = [(F0,[0,8,3]),(FM,[8,9,2,3]),(FR,[9,1,2])]
    else:
        cells = [(F0,[0,8,3]),(FM,[8,9,2,3]),
                 (FM+beta*K(2),[9,11,2]),(FR,[11,1,2])]
    results = []
    for f,cycle in cells:
        assert s.diff(f,u,2)+s.diff(f,v,2)==2
        results.append([(i,j,*edge_max(f,i,j)) for i,j in zip(cycle,cycle[1:]+cycle[:1])])
    gap = max(val-C for row in results for _,_,val,_ in row)
    print("coefficient on ray 2->9:",beta,"maximum excess:",gap)
    if gap<=0:
        for (f,cycle),row in zip(cells,results):
            print("cell",cycle,"edge maxima minus C and interior stationary parameters:",
                  [(i,j,val-C,ts) for i,j,val,ts in row])
            print("factored gap:",s.factor(C-f))
            print("det(half Hessian):",s.factor(s.hessian(f,(u,v)).det()/4))
        break
else:
    print("No tested split certified.")

p = {2:Q(103936,1295205),3:Q(17288192,34544265),4:Q(53204,422991),
     8:Q(10201,53557),15:Q(560512,5439861)}
J = {(2,3):Q(237568,245925),(2,15):Q(2242048,20464239),
     (3,4):Q(851264,6062871),(3,8):Q(1958592,4873687)}
assert sum(p.values())==1 and all(w>0 for w in [*p.values(),*J.values()])
for i in p:
    for d,rate in enumerate([1,3]):
        assert sum(w*(X[i][d]-X[k if i==l else l][d])
                   for (k,l),w in J.items() if i in (k,l))==rate*p[i]*X[i][d]
print("verified primal moments:",[sum(w*X[i][d]**2 for i,w in p.items()) for d in range(2)])
```
