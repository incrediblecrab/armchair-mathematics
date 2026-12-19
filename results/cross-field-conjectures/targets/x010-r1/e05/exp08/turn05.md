```python
import itertools as it
import sympy as s

Q = s.Rational
z = Q(1,3)
g = Q(2,3)
m = ((1+z)/2, (1+g)/2)  # Cut from the lower apex b to the midpoint of de.

def check(r,k):
    w = r*z/(r-2) + Q(k,r*r)
    X = dict(a=(-1,-g), b=(w,-1), c=(1,-g), d=(1,g), e=(z,1), f=(-1,g))
    # Take B's coefficient to be one. On the right cell use R, on the left L.
    # L-R = 2h K_b; the cut's counterclockwise side is the left cell.
    q,h = s.symbols('q h')
    tr = -h*(r-1+r*w)
    tl = h*(r-1-r*w)
    def R(u,v): return q*u*u+v*v+h*u+tr*v*(u-1)
    def L(u,v): return q*u*u+v*v-h*u+tl*v*(u+1)
    C = q + g*g + h
    sub = s.solve([R(*X['b'])-C,L(*X['e'])-C], [q,h], dict=True)[0]
    ev = lambda f: s.factor(s.sympify(f).subs(sub))
    n = ev(q); cap = ev(C/(1+q))
    assert n>0 and ev(h)>0
    assert min(ev(4*q-tr**2),ev(4*q-tl**2))>0  # strict convexity in both cells
    u,v=s.symbols('u v')
    assert s.expand(L(u,v)-R(u,v)-2*h*((r-1)*u*v-r*w*v-u))==0
    def side(x):
        return (m[0]-w)*(x[1]+1) - (m[1]+1)*(x[0]-w)
    assert all(side(X[i])>0 for i in 'aef') and all(side(X[i])<0 for i in 'cd')
    assert all(ev(C-L(*X[i]))==0 for i in 'abef')
    assert all(ev(C-R(*X[i]))==0 for i in 'bcd')
    gaps=[ev(C-F(*m)) for F in (L,R)]
    assert min(gaps)>0

    # Seek the same vertex-only primal at all nine parameter values.
    edges = [a+b for a,b in it.combinations('abcdef',2)
             if {a,b}<=set('abef') or {a,b}<=set('bcd')]
    M=s.zeros(14,15); rhs=s.zeros(14,1); rhs[0]=1
    for i,(a,(u,v)) in enumerate(X.items()):
        M[0,i]=1; M[1+2*i,i]=-u; M[2+2*i,i]=-r*v; M[13,i]=u*u-v*v
    for j,(a,b) in enumerate(edges,6):
        for d in (0,1):
            delta=X[a][d]-X[b][d]
            M[1+2*'abcdef'.index(a)+d,j]=delta
            M[1+2*'abcdef'.index(b)+d,j]=-delta
    accepted=[]
    for j,edge in enumerate(edges,6):
        D=M.copy(); D.col_del(j)
        try:
            from sympy.polys.matrices.exceptions import DMNonInvertibleMatrixError
            mat,den=D.to_DM().inv_den()
        except DMNonInvertibleMatrixError:
            continue
        x=mat.to_Matrix()[:,0]/mat.domain.to_sympy(den)
        if min(x[:6])<=0 or min(x[6:])<0: continue
        assert D*x==rhs
        assert sum(x[i]*u**2 for i,(u,v) in enumerate(X.values()))==cap
        accepted.append(edge)
    assert accepted
    print((r,k),'full-polygon capacity',cap,'possible omitted cables',accepted,flush=True)
    if (r,k)==(16,0):
        print('collision q,h,C,midpoint gaps:',n,ev(h),ev(C),gaps)
    return set(accepted)

common=None
for r,k in it.product((16,32,64),(-1,0,1)):
    ok=check(r,k)
    common=ok if common is None else common & ok
print('uniformly removable cables:',sorted(common))
```
