```python
import sympy as s

t = s.symbols('t', real=True)
Q, F = s.Rational, s.factor
end = Q(1,4)
r = 8-4*t
H = (-6+3*t/11, -7*t/11)
G = (-3*t/13, -3-5*t/13)
Z = (9*r/(5*(r-1)), 3/(r-1))
L = (-6*r/(r-1), 14/(r-1))
Y = (7*r*H[0]/(7*(r-1)+H[1]), s.Integer(7))
T1 = (Q(1001376,91595),Q(4725,2617))
T2 = (Q(581472,52115),Q(2070,1489))
det = lambda x,y: F(x[0]*y[1]-x[1]*y[0])
K = lambda x,h: F((x[0]-h[0])*r*x[1]-(x[1]-h[1])*x[0])

# Sturm test, removing only endpoint zeros before counting. A rational
# function has constant strict sign inside if it has no poles or zeros there.
def signs(q):
    q = F(q)
    if q == 0:
        return (0,0,0,0,0)
    n,d = [s.Poly(a,t,domain=s.QQ) for a in s.fraction(q)]
    deg = n.degree()
    assert d.count_roots(0,end)==0
    for a in (s.Integer(0),end):
        f = s.Poly(t-a,t,domain=s.QQ)
        while n.eval(a)==0:
            n = n.exquo(f)
    return (s.sign(q.subs(t,0)),s.sign(q.subs(t,end/2)),s.sign(q.subs(t,end)),
            n.count_roots(0,end),deg)
def positive(q, strict_endpoints=True):
    l,m,h,k,_ = signs(q)
    assert m==1 and k==0 and min(l,h)>=(1 if strict_endpoints else 0), (q,signs(q))

for name,x,h in [('L',L,H),('Y',Y,H),('Z',Z,G)]:
    assert K(x,h)==0
    slacks = [42+7*x[0]+3*x[1],6+t+x[0]+2*x[1],9-5*x[0]+3*x[1],7-x[1]]
    print(name,'identically active sides:',[i for i,f in enumerate(slacks) if F(f)==0])
    for f in slacks:
        if F(f)!=0:
            positive(f,False)

# Set the H--G bridge conductance to one. Each two-site group's
# total load is its end's force from that bridge.
def tree(W):
    X = [H,G,W,Z]
    p,j = [None]*4,{(0,1):s.Integer(1)}
    for i,k,a in [(0,2,1),(1,3,-1)]:
        f = (a*(H[0]-G[0]),a*(H[1]-G[1])/r)
        d = det(X[i],X[k])
        p[i],p[k] = F(det(f,X[k])/d), F(det(X[i],f)/d)
        j[i,k] = F(r*p[k]*X[k][1]/(X[k][1]-X[i][1]))
    for q in list(p)+list(j.values()):
        positive(q)
    for i in range(4):
        for k,rate in enumerate([1,r]):
            assert F(sum(w*(X[i][k]-X[b if a==i else a][k])
                         for (a,b),w in j.items() if i in (a,b))-p[i]*rate*X[i][k])==0
    M = F(sum(p))
    return tuple(F(sum(pi*x[k]**2 for pi,x in zip(p,X))/M) for k in (0,1))

TY,TL = tree(Y),tree(L)
assert tuple(a.subs(t,0) for a in TY)==T1
assert tuple(a.subs(t,0) for a in TL)==T2
print('Both four-site trees: dictionary membership, (2.1), and strict positivity certified on [0,1/4].')
for name,D,T in [('Y alone',TY,T1),('L alone',TL,T2),
                 ('(1-2t)Y + 2t L',tuple(F((1-2*t)*y+2*t*l) for y,l in zip(TY,TL)),T1)]:
    print(name)
    print('  moments at 1/8:',tuple(F(q.subs(t,Q(1,8))) for q in D))
    print('  moments at 1/4:',tuple(F(q.subs(t,end)) for q in D))
    for k in (0,1):
        gap = F(D[k]-T[k])
        print('  coordinate',k,'gap/t sign (left,mid,right,interior root count,numerator degree):',
              signs(F(gap/t)),'initial slope:',F((gap/t).cancel().subs(t,0)),flush=True)
```
