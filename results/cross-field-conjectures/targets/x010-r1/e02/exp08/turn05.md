```python
import sympy as s
from functools import lru_cache

# Certify whole parameter intervals for the explicit extensions (1,2,3,4)/12.
# a=(n^2-3)/12. On the radical chart, use the lower leaf abscissa x itself
# as parameter: its equation with upper hub R solves rationally for a.
Q=s.Rational
x=s.symbols("x")
L,R,D,Z=Q(-13,12),Q(19,6),Q(3,4),Q(16,3)
leaf_a=s.factor((x-Q(5,2)*(x-R))/((5-x)*(x-R)))
yl,yr=Q(49,10),Q(99,20)
al,ar=[leaf_a.subs(x,y) for y in (yl,yr)]
print("leaf parameter:",leaf_a,"endpoint a:",al,ar,flush=True)

def compact(v):
    return s.factor(s.cancel(v))

def chart(name,a,left,top,leaf=False):
    X=[left,s.Integer(0),R]; Y=[D,top]; U=X+Y
    m=-a/(1+a)
    W=(40*a+10)/(1+a)**2
    vd=compact((-5*m-D)*(top+5*m))
    vh=compact((W-vd)/5)
    P=[compact(Q(5,6)*(vh+(m-X[(i+1)%3])*(m-X[(i+2)%3]))/
               ((u-X[(i+1)%3])*(u-X[(i+2)%3]))) for i,u in enumerate(X)]
    P += [compact((top+5*m)/(6*(top-D))),compact((-5*m-D)/(6*(top-D)))]
    c=a+Q(1,2)
    C=[compact(a*u+c if i<3 else -a*u+5*c) for i,u in enumerate(U)]
    G=[compact(q*g) for q,g in zip(P,C)]
    coeff=3*a/(3*a+1); b2=(3*a+1)**2/(12*a+3); rho=6*a+3
    V=[compact(coeff*u+(1 if i<3 else -5)) for i,u in enumerate(U)] # v/b
    T=5*(3*a+1)/(3*(a+1))
    def mean(f):return sum(p*f(u,v) for p,u,v in zip(P,U,V))
    identities=[
        sum(P[:3])-Q(5,6),sum(P[3:])-Q(1,6),
        mean(lambda u,v:u),mean(lambda u,v:v),mean(lambda u,v:u*v),
        mean(lambda u,v:u*u)-T,b2*mean(lambda u,v:v*v)-T,
        sum(G[:3])-sum(G[3:]),
        sum((G[i]-P[i])*U[i] for i in range(3))-sum(G[j]*U[j] for j in (3,4)),
        sum((G[i]-P[i])*U[i] for i in (3,4))-sum(G[j]*U[j] for j in range(3)),
    ]
    identities += [rho*v-coeff*u-(6 if i<3 else -6)*cc for i,(u,v,cc) in enumerate(zip(U,V,C))]
    if leaf: identities.append((top-R)*C[-1]-top)
    if left!=L: identities.append(C[0])
    if not leaf and top!=Z: identities.append(V[-1])
    assert all(compact(f)==0 for f in identities),name
    cond={}
    for i,f in enumerate(P):cond[f"mass{i}"]=(f,False)
    for i,f in enumerate(C):cond[f"budget{i}"]=(f,False)
    for label,f in [("X0-L",left-L),("Z-Y1",Z-top)]:cond[label]=(f,False)
    for label,f in [("X1-X0",-left),("X2-X1",R),("Y1-Y0",top-D)]:
        cond[label]=(f,True)
    if leaf:cond["da/dx"]=(s.diff(a,x),True)
    # Increasing quantile matching is a single coupling that attains the
    # smallest opposite-coordinate sum on every prefix of either rail.
    for rail,opp in [(list(range(3)),[3,4]),([3,4],list(range(3)))]:
        for j in range(1,len(rail)):
            I=rail[:j]
            for t,yidx in enumerate(opp):
                y=U[yidx]
                f=sum((G[i]-P[i])*U[i]-y*G[i] for i in I)
                f+=sum((y-U[i])*G[i] for i in opp[:t])
                cond[f"prefix{I[-1]}@{yidx}"]=(compact(f),False)
    return {nm:(compact(f),strict) for nm,(f,strict) in cond.items()},len(identities)

@lru_cache(None)
def inner_roots(poly,l,h):
    p=s.Poly(poly,x,domain=s.QQ)
    for end in (l,h):
        if end!=s.oo:
            while p.degree()>0 and p.eval(end)==0:
                p=p.exquo(s.Poly(x-end,x,domain=s.QQ))
    return p.count_roots(l,h) if p.degree()>0 else 0

def check(C,l,h):
    failures=[]; factors=set()
    for label,(v,strict) in C.items():
        if v==0:
            if strict: failures.append((label,"identically zero"))
            continue
        num,den=s.fraction(v)
        for pol,is_den in [(num,False),(den,True)]:
            for poly,k in s.factor_list(pol,x)[1]:
                factors.add(poly)
                if (is_den or strict) and (poly.subs(x,l)==0 or (h!=s.oo and poly.subs(x,h)==0)):
                    failures.append((label,"endpoint zero",str(poly)))
                if (is_den or strict or k%2) and inner_roots(poly,l,h):
                    failures.append((label,"interior root",str(poly)))
        u=l+1 if h==s.oo else (l+h)/2
        while num.subs(x,u)==0: u=(l+u)/2
        if v.subs(x,u)<=0: failures.append((label,"negative sample",str(u)))
    return failures,len(factors),max((s.degree(p,x) for p in factors),default=0)

charts=[
    ("endpoint", x,L,Z,False,Q(1,4),al),
    ("leaf",leaf_a,L,x,True,yl,yr),
    ("axis",x,L,5+5/(3*x),False,ar,Q(6)),
    ("tangent+axis",x,-1-1/(2*x),5+5/(3*x),False,Q(6),s.oo)
]
store={}
for name,a,left,top,isleaf,lo,hi in charts:
    C,n_id=chart(name,a,left,top,isleaf)
    store[name]=C
    bad,nfac,degree=check(C,lo,hi)
    print(name,"parameter interval",lo,hi,"identities",n_id,"inequalities",len(C),
          "distinct nonconstant factors",nfac,"max degree",degree,"failures",bad,flush=True)

# If the first rational break choices weren't in an overlap, try nearby
# rational leaf parameters. Both sides of each handoff must be certified.
for loB,hiB,side in [(Q(1,4),al,"left"),(ar,Q(6),"right")]:
    for q in ([yl]+[Q(j,1000) for j in range(4880,4941)] if side=="left"
              else [yr]+[Q(j,1000) for j in range(4930,4961)]):
        aq=leaf_a.subs(x,q)
        if side=="left" and Q(1,4)<aq<ar and q<yr:
            if not check(store["endpoint"],Q(1,4),aq)[0] and not check(store["leaf"],q,yr)[0]:
                print("certified left handoff (y,a)",q,aq); break
        if side=="right" and al<aq<6 and yl<q:
            if not check(store["leaf"],yl,q)[0] and not check(store["axis"],aq,Q(6))[0]:
                print("certified right handoff (y,a)",q,aq); break
```
