```python
from fractions import Fraction as F
from itertools import product
from math import isqrt
import sympy as sp

# Replace the obstructed axis-aligned leaf by one sign split. Check it on
# a full 9-dimensional neighborhood, not just the fixed-shape rotation seam.
B0 = sp.Matrix([[4,2,4],[4,-3,-6],[4,7,-2]])
u = sp.symbols("u:9")
B = B0 + sp.Matrix(3,3,u)
C = sp.Matrix.hstack(*(B[:,(i+1)%3].cross(B[:,(i+2)%3]) for i in range(3)))
e1,e2,e3 = [sp.eye(3)[:,i] for i in range(3)]
cut = C[2,0]
Pplus = [e1]
Mplus = [e1,e1-e3,e1+e2]
Pminus = [e1-e2,e1-e2+e3]
Mminus = [e1,-e2]
tests = {}
def require(name,expr):
    p = sp.Poly(expr,*u)
    coeff = [0]*(int(p.total_degree())+1)
    for mon,a in p.terms():
        d = sum(mon)
        coeff[d] += int(abs(a)) if d else int(a)
    assert coeff[0]>0,(name,p)
    tests[name]=tuple(coeff)

require("positive determinant",B.det())
for branch,P,M,sig in [("+",Pplus,Mplus,(1,1,1)),("-",Pminus,Mminus,(1,1,-1))]:
    assert all(n.dot(m)==1 for n in P for m in M)
    for side,(T,labels) in enumerate(((B,P),(C,M))):
        for j,n in enumerate(labels):
            for i,t in enumerate(T*n):
                if side==1 and j==0 and i==2:
                    assert sp.expand(t-cut)==0
                else:
                    require(f"{branch} orthant side {side} label {j} coordinate {i}",sig[i]*t)
    if branch=="+":
        # x=B*n. For the unscaled dual, barycentric weights for x/(x.x)
        # equal [m0 m1 m2]^{-1} B^T x / (x.x); all sum to one.
        N=sp.Matrix.hstack(*M)
        weights=N.inv()*B.T*B*P[0]
        den=(B*P[0]).dot(B*P[0])
        assert sp.expand(sum(weights)-den)==0
        for j,w in enumerate(weights): require(f"+ face weight {j}",w)
        print("Point-face dual weights at equality:",
              [F(int(w.subs(dict.fromkeys(u,0))),int(B0[:,0].dot(B0[:,0]))) for w in weights])
    else:
        # Orthogonal projection onto a segment [v,w] has nonnegative
        # barycentric numerators v.(v-w) and w.(w-v), denominator |v-w|^2.
        for side,(T,labels) in enumerate(((B,P),(C,M))):
            a,b=(T*n for n in labels)
            h=a.dot(a-b); k=b.dot(b-a)
            assert sp.expand(h+k-(a-b).dot(a-b))==0
            require(f"- segment {side} first projection numerator",k)
            require(f"- segment {side} second projection numerator",h)
            h,k=(int(t.subs(dict.fromkeys(u,0))) for t in (h,k))
            print("Edge-edge weights, side",side,":",[F(k,h+k),F(h,h+k)])
        # Each projected point is perpendicular to both segment directions:
        # one by projection, the other by the all-ones pairing matrix.
        # The nonzero segment directions are perpendicular to each other.
        # Hence the projected points are parallel and their pairing is 1.

def lower(coeff,r):
    return coeff[0]-sum(a*r**d for d,a in enumerate(coeff[1:],1))
def passes(r): return all(lower(c,r)>0 for c in tests.values())
assert passes(F(0)) and not passes(F(1))
lo,hi=0,4096
while hi-lo>1:
    mid=(hi+lo)//2
    if passes(F(mid,4096)): lo=mid
    else: hi=mid
radius=F(lo,4096)
assert radius>0 and passes(radius)
print("Closed physical basis box |B_ij-B0_ij| <=",radius,
      "; strict polynomial checks:",len(tests))
print("Limiting Taylor check(s) at next 1/4096 increment:",
      [(name,c) for name,c in tests.items() if lower(c,F(hi,4096))<=0])
print("COMPLETE LOCAL TREE: split sign of",sp.expand(cut),
      "; >=0: primal", [list(n) for n in Pplus],"dual",[list(n) for n in Mplus],
      "; <=0: primal",[list(n) for n in Pminus],"dual",[list(n) for n in Mminus])
# On each child all its vectors are in the stated common orthant. Therefore
# min_P ||Bn||_1 * min_M ||B^-T m||_1 <= ||x||_1^2/(x.x) <= 3.
# Both children include zero. The test above checks signs throughout each
# child, using no equality tolerance and no integer-basis restriction.

# Embed an explicit eight-dimensional chart box in that physical box.
# Original coordinates: B=sqrt(48)*S^T R(q)T, S:(x,y,z)->(y,z,x).
# All interval endpoints in the following independent containment check
# are rational; the radical enclosures follow by integer square roots.
def pair(x): return x if isinstance(x,tuple) else (F(x),F(x))
def add(*args): return tuple(sum(z) for z in zip(*map(pair,args)))
def neg(x):
    l,h=pair(x); return -h,-l
def mul(x,y):
    p=[a*b for a,b in product(pair(x),pair(y))]
    return min(p),max(p)
def div(x,y):
    l,h=pair(y); assert l>0
    return mul(x,(1/h,1/l))
def radical(n):
    k=2**40; j=isqrt(n*k*k)
    assert j*j<=n*k*k<(j+1)**2
    return F(j,k),F(j+1,k)
rt2,rt3,rt6=map(radical,(2,3,6))
center=[pair(F(1,2)),pair(-F(1,3)),pair(F(2,5)),
        mul(F(5,12),rt6),mul(F(2,3),rt2),
        add(-2,neg(rt3),rt2,rt6),add(rt2,neg(rt3)),add(-1,rt2)]
def chart_root(bits):
    H=1<<bits
    # Round out, then extend one full grid step on each side so this is
    # not an accidental center lying on a rational subdivision endpoint.
    r=[(F(int((l*H)//1)-1,H),F(int(-((-h*H)//1))+1,H)) for l,h in center]
    r[0]=(r[0][0],F(1,2)) # KZ size-reduced boundary
    return r
def enclosure(box):
    a,b,c,r,s,x,y,z=box
    X,Y,Z=[mul(t,t) for t in (x,y,z)]
    h=add(1,X,Y,Z)
    xy,xz,yz=mul(x,y),mul(x,z),mul(y,z)
    R=((add(1,X,neg(Y),neg(Z)),mul(2,add(xy,neg(z))),mul(2,add(xz,y))),
       (mul(2,add(xy,z)),add(1,neg(X),Y,neg(Z)),mul(2,add(yz,neg(x)))),
       (mul(2,add(xz,neg(y))),mul(2,add(yz,x)),add(1,neg(X),neg(Y),Z)))
    T=((1,a,b),(0,r,mul(r,c)),(0,0,s))
    factor=div(radical(48),h)
    return [[mul(factor,add(*(mul(R[(i+2)%3][k],T[k][j]) for k in range(3))))
             for j in range(3)] for i in range(3)]
for bits in range(5,31):
    chart=chart_root(bits)
    assert all(a<=l<=h<=b for (a,b),(l,h) in zip(chart,center))
    E=enclosure(chart)
    err=max(abs(t-int(B0[i,j])) for i,j in product(range(3),repeat=2) for t in E[i][j])
    if err<=radius: break
else: raise AssertionError("no chart enclosure")
print("Certified closed KZ-chart box in (a,b,c,r,s,x,y,z), endpoints /",2**bits,
      ":",[(int(l*2**bits),int(h*2**bits)) for l,h in chart])
print("Maximum entry error bounded above by", F(-((-err*2**20)//1),2**20),
      "; no rejection of chart-seam or KZ ties was needed.")
print("Local subtree complete at 3. No claim that the rest of the global forest is certified.")
```
