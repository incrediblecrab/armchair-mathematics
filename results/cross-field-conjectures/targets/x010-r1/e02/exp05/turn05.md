```python
import itertools
import sympy as s

Q = s.Rational
k, z = s.symbols("k z")
a, b = Q(4,3), Q(17,6)
X = [(-3+2*a,-3+a),(-3+2*b,-3+b),(-3+k*a,-3+2*k*a),
     (-3+k*b,-3+2*k*b),(0,-Q(3,2)),(-Q(3,2),0),(0,3)]
graphs = [
    ("0123","01 02 03 13 23",Q(3,4)),
    ("1235","12 13 15 23 35",Q(1)),
    ("0134","01 03 13 14 34",Q(1)),
    ("01345","03 05 13 14 34 35",Q(21,20)),
    ("46","46",Q(11,10)),
    ("0123","02 03 12 13 23",Q(11,10)),
    ("0123","01 02 03 12 13",Q(23,20)),
]
f,g = 4*k**2*z/3-k, 5-4*z/3
h,j = 1-5/k+(1+4/k)*z/3, 1-5/k+(11-4*k)*z/3
m,D = s.symbols("m D")
def E(w):
    p=s.Poly(w,z)
    return p.nth(0)+m*p.nth(1)+D*p.nth(2)
eq = [E(f*h),E(g*j)]
G,r=s.linear_eq_to_matrix(eq,[m,D])
print("column system determinant:",s.factor(G.det()))
print("augmented minors:",[s.factor(G[:,i].row_join(r).det()) for i in range(2)])
sol=s.solve(eq,[m,D],dict=True)[0]
mu=s.factor(sol[m])
V=s.factor(sol[D]-mu**2)
slack=s.factor((mu-a)*(b-mu)-V)
L,U=mu-V/(b-mu),mu+V/(mu-a)
def Ew(w,l,r):
    return s.factor(((r-mu)*w.subs(z,l)+(mu-l)*w.subs(z,r))/(r-l))
raw=f*(-3+2*z)**2+g*(-3+k*z)**2
rawB=f*(-3+z)**2+g*(-3+2*k*z)**2
targets=[]
for l,r in [(a,U),(L,b)]:
    A=s.factor(Ew(raw,l,r)/Ew(f+g,l,r))
    B=s.factor(Ew(rawB,l,r)/Ew(f+g,l,r))
    assert s.cancel(A+B-Q(9,2))==0
    targets.append(A)
print("exact targets",targets)

def solvegraph(expr):
    ids,eds,q=expr
    I=list(map(int,ids))
    edges=[tuple(map(int,e)) for e in eds.split()]
    n=len(I)
    M=s.zeros(2*n+1,n+len(edges))
    M[0,:n]=s.ones(1,n)
    for i,ix in enumerate(I):
        u,v=X[ix]
        M[2*i+1,i],M[2*i+2,i]=-u,-3*v
    for c,(i,j) in enumerate(edges,n):
        for d in range(2):
            dx=X[i][d]-X[j][d]
            M[2*I.index(i)+1+d,c]=dx
            M[2*I.index(j)+1+d,c]=-dx
    rhs=s.eye(2*n+1)[:,0]
    rows=list(M.subs(k,q).T.rref()[1])
    assert len(rows)==M.cols
    B,R=M[rows,:].to_DM().unify(rhs[rows,:].to_DM())
    yn,yd=B.solve_den(R)
    y=(yn.to_Matrix()/yn.domain.to_sympy(yd)).applyfunc(s.factor)
    assert all(s.cancel(v)==0 for v in M*y-rhs)
    A=s.factor(sum(y[i]*X[ix][0]**2 for i,ix in enumerate(I)))
    B=s.factor(sum(y[i]*X[ix][1]**2 for i,ix in enumerate(I)))
    assert s.cancel(A+B-Q(9,2))==0
    membership=[]
    for ix,w in [(5,Q(3,2)),(6,3)]:
        if ix in I: membership.extend([w-k*a,k*b-w])
    return list(y)+membership,A

# Exact signs of rational functions, including *at* roots and poles.
polys={}
def encodepoly(p):
    c,fs=s.factor_list(p,k)
    acc=[]
    for g,e in fs:
        G=s.Poly(g,k).monic()
        if G not in polys: polys[G]=len(polys)
        c*=s.Poly(g,k).LC()**e
        acc.append((polys[G],e))
    return int(s.sign(c)),acc
def encode(w):
    n,d=s.fraction(s.cancel(w))
    return encodepoly(n),encodepoly(d)
def sign(p,sg):
    c,fs=p
    for i,e in fs: c*=sg[i]**e
    return c
def holds(cs,sg,strict=False):
    for n,d in cs:
        u,v=sign(n,sg),sign(d,sg)
        if v==0 or u*v<0 or (strict and u==0): return False
    return True

dom=[encode(v) for v in (mu-a,b-mu,V,slack)]
admiss=[encode(v) for v in (f.subs(z,a),g.subs(z,b),h.diff(z),j.diff(z),
                             1+1/k-a,b-1-1/k,mu-a,b-mu)]
C=[]
for i,graph in enumerate(graphs):
    y,A=solvegraph(graph)
    print("graph",i,graph[:2],"A",A)
    C.append(([encode(v) for v in y],[encode(v-A) for v in targets],
              [encode(A-v) for v in targets]))
lo,hi=Q(1,2),Q(2)
P=list(polys)
roots=s.polys.polytools.intervals(P,eps=Q(1,10**11),inf=lo,sup=hi)
roots=[(iv,set(ix)) for iv,ix in roots if iv[0]>lo and iv[1]<hi]
cuts=[((lo,lo),set())]+roots+[((hi,hi),set())]
def label(i):
    (l,r),ix=cuts[i]
    if l==r: return str(l)
    return str(s.primitive(P[min(ix)].clear_denoms()[1].as_expr())[1])+" @ "+str(round(float((l+r)/2),9))
def sg_at(q):
    return [int(s.sign(p.eval(q))) for p in P]
def check(sg):
    if not holds(dom,sg): return None
    assert holds(admiss,sg,True)
    low,high=[],[]
    for i,(feas,le,ge) in enumerate(C):
        if holds(feas,sg):
            if holds(le,sg): low.append(i)
            if holds(ge,sg): high.append(i)
    assert low and high,(low,high)
    return low,high

cells=[]
for i in range(len(cuts)):
    (l,r),zero=cuts[i]
    sg=sg_at((l+r)/2)
    for ix in zero: sg[ix]=0
    cells.append(check(sg))
    if i+1<len(cuts):
        left,right=r,cuts[i+1][0][0]
        assert left<right
        cells.append(check(sg_at((left+right)/2)))
print("verified admissible open cells",sum(c is not None for c in cells[1::2]),
      "and cut points",sum(c is not None for c in cells[::2]))
for side in range(2):
    i=0
    while i<len(cells):
        if cells[i] is None: i+=1; continue
        def end(idx):
            j=i
            while j+1<len(cells) and cells[j+1] is not None and idx in cells[j+1][side]: j+=1
            return j
        j,idx=max((end(idx),idx) for idx in cells[i][side])
        print(("lower","upper")[side],"graph",idx,"from",label(i//2),"(" if i%2 else "[",
              "to",label((j+1)//2),")" if j%2 else "]")
        i=j+1

# Sharp moment-only bounds on the full skew contact set; both are attained
# by graphs 2 and 1, whose force equations were solved above.
u,v=s.symbols("u v")
F=(u+Q(1,6))*(u-2*v-3)
print("skew lower certificate:",s.expand(F),
      "on plus/minus:",[s.factor(F.subs({u:x,v:y})) for x,y in
                        [(-3+2*z,-3+z),(-3+z,-3+2*z)]])
for gi in (2,1):
    y,A=solvegraph(graphs[gi])
    print("skew exact witness",gi,[s.sympify(v).subs(k,1) for v in y[:len(graphs[gi][0])+len(graphs[gi][1].split())]],
          "A =",A.subs(k,1))
```
