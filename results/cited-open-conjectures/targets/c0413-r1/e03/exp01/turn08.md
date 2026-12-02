```python
from itertools import permutations, combinations
import signal
import sympy as s

E = tuple(range(5))
S = list(permutations(E))
A = [g for g in S if sum(g[i] > g[j] for i in E for j in range(i+1,5)) % 2 == 0]
def mul(g,h): return tuple(g[i] for i in h)
def conj(x,g): return tuple(g[x[g.index(i)]] for i in E)
K = sorted({conj((0,2,1,4,3),g) for g in A})
T = [[K.index(conj(x,y)) for y in K] for x in K]
h = S[25]
assert h == (1,0,2,4,3)
def orbits(a):
    return sorted({tuple(sorted({i,a[i]})) for i in range(len(a))})
O = orbits([K.index(conj(x,h)) for x in K])
C = [E]
for i in range(4): C.append(mul((1,2,3,4,0),C[-1]))
Cs = sorted({tuple(sorted(conj(x,g) for x in C)) for g in A})
def six(g):
    return tuple(Cs.index(tuple(sorted(conj(x,g) for x in H))) for H in Cs)
F = s.Matrix([[int(g[i]==i) for g in K] for i in E])
P = s.Matrix([[int(i in c) for c in O] for i in range(15)])
def fixed_sumzero(action):
    Oa = orbits(action(h))
    anchor = next(c for c in Oa if len(c)==1)
    rem = [c for c in Oa if c!=anchor]
    V = s.Matrix([[int(i in c)-len(c)*int(i in anchor) for c in rem]
                  for i in range(len(action(h)))])
    rows = [c[0] for c in rem]
    R = [V.extract([action(g)[i] for i in rows],range(len(rem))) for g in K]
    return V,rows,R
V4,rows4,R4 = fixed_sumzero(lambda g:g)
V5,rows5,R5 = fixed_sumzero(six)

def timeout(*args): raise TimeoutError
signal.signal(signal.SIGALRM,timeout)
def primitive(expr,X):
    p=s.Poly(expr,*X,domain=s.QQ).clear_denoms(convert=True)[1].primitive()[1]
    return p.as_expr() if p.LC()>0 else -p.as_expr()

for active in [False,True]:
    H = s.ones(1,15)*P if active else F*P
    G = P*s.Matrix.hstack(*H.nullspace())
    X = s.symbols('x:'+str(G.cols))
    u = G*s.Matrix(X)
    assert sum(u)==0
    f=F*u
    B4=sum((a*b for a,b in zip(u,R4)),s.zeros(2))-s.eye(2)
    B5=sum((a*b for a,b in zip(u,R5)),s.zeros(3))-s.eye(3)
    # The binary rank certificates give two independent fixed vectors
    # of T_u on the three-dimensional h-fixed six-point sum-zero space.
    eq=[B5.extract(i,j).det() for i in combinations(range(3),2)
        for j in combinations(range(3),2)]
    if active: eq.append(B4.det())
    w=[-z for z in u]
    for i in range(15):
        for j in range(15):
            w[T[i][j]] += u[i]*u[j]
    eq.extend(w[c[0]] for c in O)
    eq=list(dict.fromkeys(primitive(z,X) for z in eq if z.expand()!=0))
    print("natural active",active,"h-orbits",O,"coordinates",list(u),
          "variables",len(X),"quadrics",len(eq),flush=True)
    signal.alarm(110)
    try:
        gb=s.groebner(eq,*X,order='grevlex',domain=s.QQ)
        print("Groebner basis size",len(gb.polys),"degrees",
              [p.total_degree() for p in gb.polys],"zero dimensional",gb.is_zero_dimensional,flush=True)
        for p in gb.polys:
            if len(p.terms())<=12:
                print(" short relation:",s.factor(p.as_expr()),flush=True)
        def nf(z): return gb.reduce(z.expand())[1]
        for name,z in [('u norm',u.dot(u)),('f norm',f.dot(f)),
                       ('B5 trace',s.trace(B5)),('B4 trace',s.trace(B4)),
                       ('h coefficient',u[K.index(h)]),
                       ('h-centralizer sum',sum(u[c[0]] for c in O if len(c)==1))]:
            # Test whether z takes only finitely many values on this necessary locus.
            r=s.Integer(1)
            normals=[{(0,)*len(X):s.Integer(1)}]
            normal1=nf(z)
            for k in range(1,7):
                r=nf(r*normal1)
                normals.append(s.Poly(r,*X,domain=s.QQ).as_dict())
                mons=sorted(set().union(*(v.keys() for v in normals)))
                dep=s.Matrix([[v.get(m,0) for v in normals] for m in mons]).nullspace()
                if dep:
                    t=s.Symbol('t')
                    print(" exact",name,"annihilator",
                          s.factor(sum(a*t**j for j,a in enumerate(dep[0]))),flush=True)
                    break
            else:
                print(" varying",name,"normal form terms",len(s.Poly(normal1,*X).terms()),flush=True)
    except TimeoutError:
        print("symbolic time cap for this locus",flush=True)
    finally:
        signal.alarm(0)
```
