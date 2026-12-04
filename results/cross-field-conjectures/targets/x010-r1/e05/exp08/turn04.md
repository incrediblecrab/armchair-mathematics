```python
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt
from itertools import combinations
import sympy as sp

# Exact sums of rational multiples of square roots of squarefree integers.
@lru_cache(None)
def prime(d):
    return int(next(iter(sp.factorint(d))))

class R:
    def __init__(self,x=0):
        self.t=x if isinstance(x,dict) else ({1:F(x)} if x else {})
    def __bool__(self): return bool(self.t)
    def __neg__(self): return R({d:-v for d,v in self.t.items()})
    def __add__(self,y):
        if not isinstance(y,R): y=R(y)
        t=self.t.copy()
        for d,v in y.t.items():
            t[d]=t.get(d,0)+v
            if not t[d]: del t[d]
        return R(t)
    __radd__=__add__
    def __sub__(self,y): return self+(-y)
    def __rsub__(self,y): return y+(-self)
    def __mul__(self,y):
        if not isinstance(y,R): y=R(y)
        t={}
        for d,a in self.t.items():
            for e,b in y.t.items():
                g=gcd(d,e); f=(d//g)*(e//g)
                t[f]=t.get(f,0)+g*a*b
        return R({d:v for d,v in t.items() if v})
    __rmul__=__mul__
    def inv(self):
        if not self: raise ZeroDivisionError
        if self.t.keys()=={1}: return R(1/self.t[1])
        p=prime(next(d for d in self.t if d!=1))
        z=R({d:(-v if d%p==0 else v) for d,v in self.t.items()})
        return z*(self*z).inv()
    def __truediv__(self,y): return self*(y if isinstance(y,R) else R(y)).inv()
    def interval(self,bits):
        lo=hi=F(0); q=1<<bits
        for d,c in self.t.items():
            if d==1: lo+=c; hi+=c; continue
            n=isqrt(d*q*q); a=c*n/q; b=a+c/q
            lo+=min(a,b); hi+=max(a,b)
        return lo,hi
    def sign(self):
        if not self: return 0
        n=32
        while True:
            l,h=self.interval(n)
            if l>0: return 1
            if h<0: return -1
            n*=2
    def __str__(self):
        if not self: return "0"
        return " + ".join(str(c)+(("*sqrt(%d)"%d) if d!=1 else "")
                          for d,c in sorted(self.t.items()))

def convert(x):
    out={}
    for term in sp.Add.make_args(sp.expand(x)):
        c,a=term.as_coeff_Mul()
        if not c: continue
        if a==1: d=1
        else:
            assert a.is_Pow and a.exp==sp.S.Half and a.base.is_Integer
            d=int(a.base)
        out[d]=F(int(c.p),int(c.q))
    return R(out)

def solve(A,b):
    orig=A; B=[row[:]+[c] for row,c in zip(A,b)]; n=len(A[0])
    for j in range(n):
        h=next((i for i in range(j,len(B)) if B[i][j]),None)
        assert h is not None,("rank deficient",j,n)
        B[j],B[h]=B[h],B[j]; g=B[j][j].inv()
        B[j][j:]=[v*g for v in B[j][j:]]
        for i in range(j+1,len(B)):
            q=B[i][j]
            if q: B[i][j:]=[x-q*y for x,y in zip(B[i][j:],B[j][j:])]
    x=[R() for j in range(n)]
    for j in reversed(range(n)):
        x[j]=B[j][-1]-sum(B[j][i]*x[i] for i in range(j+1,n))
    assert all(not (sum(u*v for u,v in zip(row,x))-c) for row,c in zip(orig,b))
    return x

def geo(r,k):
    Q=sp.Rational; z=Q(1,3); w=r*z/(r-2)+Q(k,r*r); b=Q(2,3)
    V=[(-1,-b),(w,-1),(1,-b),(1,b),(z,1),(-1,b)]
    V=[tuple(map(Q,h)) for h in V]; vn="abcdef"; X={}; t=sp.Symbol("t")
    for i,((a,b),(c,d)) in enumerate(zip(V,V[1:]+V[:1])):
        X[vn[i]]=V[i]; u=a+(c-a)*t; v=b+(d-b)*t; group={}
        tests=[("u",u),("v",v),("n",(d-b)*u-r*(c-a)*v)]
        tests += [(vn[j],(r-1)*u*v-r*h*v+l*u) for j,(h,l) in enumerate(V)]
        for label,expr in tests:
            f=sp.Poly(expr,t)
            if f.degree()>0:
                for y in sp.real_roots(f):
                    if 0<y<1 and y not in group: group[y]=str(i)+label
        if i in (0,3):
            y=((z if i==0 else w)-a)/(c-a)
            assert y not in group and 0<y<1
            group[y]="Z" if i==0 else "W"
        for y in sorted(group):
            label=group[y]; assert label not in X
            X[label]=tuple(q.subs(t,y) for q in (u,v))
    return {i:tuple(map(convert,x)) for i,x in X.items()},w

def primal(X,r,p,edges):
    p=p.split(); edges=[tuple(e.split(':')) for e in edges.split()]
    n=len(p); m=n+len(edges)
    A=[[R() for j in range(m)] for i in range(1+2*n)]
    b=[R(1)]+[R() for i in range(2*n)]
    for i,h in enumerate(p):
        u,v=X[h]; A[0][i]=R(1); A[1+2*i][i]=-u; A[2+2*i][i]=-r*v
    for j,(a,h) in enumerate(edges,n):
        for d in range(2):
            diff=X[a][d]-X[h][d]
            A[1+2*p.index(a)+d][j]=diff; A[1+2*p.index(h)+d][j]=-diff
    x=solve(A,b)
    assert all(q.sign()>0 for q in x[:n]) and all(q.sign()>=0 for q in x[n:])
    assert not set(p)&{'Z','W'}
    return tuple(sum(x[i]*X[h][d]*X[h][d] for i,h in enumerate(p)) for d in range(2))

def dual(X,r,d,C,hinges,contacts):
    order=list(X); H=[]
    for h,cut in hinges:
        i=order.index(h); seq=order[i+1:]+order[:i]
        active=set(seq[seq.index(cut):]); hu,hv=X[h]
        col={}
        for j,(u,v) in X.items():
            col[j]=((r-1)*u*v-r*hu*v+hv*u) if j in active else R()
        # Verify monotonicity of the actual hinge, including collinear boundary sites.
        for j in active:
            for l in X.keys()-active:
                ju,jv=X[j]; lu,lv=X[l]
                assert ((lu-hu)*(jv-hv)-(lv-hv)*(ju-hu)).sign()>=0
        H.append(col)
    rows={i:[u,v,u*v]+[col[i] for col in H] for i,(u,v) in X.items()}
    rhs={i:C-d[0]*u*u-d[1]*v*v for i,(u,v) in X.items()}
    contacts=contacts.split()
    x=solve([rows[i] for i in contacts],[rhs[i] for i in contacts])
    assert all(y.sign()>=0 for y in x[3:])
    for i in X:
        slack=rhs[i]-sum(a*b for a,b in zip(rows[i],x))
        assert slack.sign()>=0,("negative site slack",i)
    return sum(not(rhs[i]-sum(a*b for a,b in zip(rows[i],x))) for i in X)

def check(r,k):
    X,w=geo(r,k)
    mid=("a b c d f","a:b a:f b:c b:d b:f c:d")
    end=("a c d f","a:c a:f c:d d:f")
    if k<=0:
        graphs=[("a b e f","a:e a:f b:e e:f"+(" b:f" if k<0 else "")),mid,end]
        certs=[([], "a b e"),
               ([("b","e")],"a b d e") if k<0 else ([("b","3b")],"a b d f"),
               ([], "a c d")]
    else:
        graphs=[("a e f 0e","a:e a:f e:f e:0e"),
                ("a b e f 3b","a:e a:f b:e b:3b e:f"),
                ("a b c d e f","a:e a:f b:c b:d b:e c:d e:f"),mid,end]
        certs=[([("e","Z"),("e","0e")],"a b f e Z"),
               ([("b","3b"),("e","Z"),("e","0e")],"a b d e Z f"),
               ([("b","3b"),("e","Z")],"a b d e f"),
               ([("b","3b")],"a b d f"),([], "a c d")]
    pts=[primal(X,r,*g) for g in graphs]
    top=R(0),R(1); normals=[top]
    for (a,b),(c,e) in zip(pts,pts[1:]):
        assert (b-e).sign()>0 and (c-a).sign()>0
        normals.append((b-e,c-a))
    normals.append((R(1),R(0)))
    for (a,b),(c,e) in zip(normals,normals[1:]): assert (b*c-a*e).sign()>0
    tight=[]
    for p,d,cert in zip(pts,normals,certs):
        C=sum(a*b for a,b in zip(p,d))
        tight.append(dual(X,r,d,C,*cert))
    assert not(pts[-1][0]-1) and all((1-u*u).sign()>=0 for u,v in X.values())
    j=next(j for j,(a,b) in enumerate(pts) if (a-b).sign()>=0)
    a,b=pts[j-1]; c,e=pts[j]; cap=(b*c-a*e)/(b-a+c-e)
    print("r,k,w,|S|,|T|",r,k,w,len(X)-2,len(X),"EXACT; tight counts",tight,
          "capacity S=T",str(cap),flush=True)
    for i,p in enumerate(pts):
        print(" ",i,*(str(v) for v in p),flush=True)

for r in (16,32,64):
    for k in (-1,0,1):
        try: check(r,k)
        except (AssertionError,KeyError,StopIteration) as exc:
            print("uncertified r,k",r,k,repr(exc),flush=True)
```
