```python
import numpy as np
import sympy as S
from fractions import Fraction

# First certify a sign separation using the previous full viscous time jets.
# Hold X=L^2 fixed over [0,b], but choose X=5+sqrt(2)+9*b^2 for this interval.
r = S.sqrt(2)
slope = (r-1)/40
heat = (13-209*r)/1600
corr = (171-228*r)/20800
hh = (-65-54*r)/20800
limits = [S.expand(9*slope/2 + j/4) for j in (heat, heat+corr, heat+corr+hh)]
assert [S.sign(x) for x in limits] == [1,1,-1]
print("integral / b^4 limits (heat, full mixed, all):", limits)

# Search for the stronger separation with FIXED data, cancelling the order-t
# coefficient exactly. Only the homogeneous sextic jet is needed at order t^3:
# quartic terms share a single heat profile if p+q is the only discarded pair;
# quintic terms integrate to zero by the simultaneous half-period translation.
def jets(p,q,N2,A,B,exact=False):
    one = S.Integer(1) if exact else 1.
    root = S.sqrt if exact else np.sqrt
    typ = object if exact else float
    def add(k,j): return k[0]+j[0], k[1]+j[1]
    def d(k): return k[0]**2+k[1]**2
    def cut(U,hi): return {k:v for k,v in U.items() if (d(k)>N2)==hi}
    def accum(U,k,v):
        if k in U: U[k] = U[k]+v
        else: U[k] = v
    # Strip i^j from the homogeneous time jet u_j. The first two channels
    # are horizontal; the next two are vertical sine coefficients (strip
    # another -i), and the last two are vertical cosine coefficients.
    u0 = {}
    for idx,(k,amp) in enumerate(((p,A),(q,B))):
        for sign in (-1,1):
            u0[sign*k[0],sign*k[1]] = (one*amp/2)*np.array(
                [-k[1], k[0], sign*int(idx==0), sign*int(idx==1),
                 int(idx==0), int(idx==1)], dtype=typ)
    def adv(U,V):
        out={}
        for j,u in U.items():
            for k,v in V.items():
                g=u[0]*k[0]+u[1]*k[1]
                if g!=0: accum(out,add(k,j),g*v)
        return out
    def nextjet(seq,m):
        out={}
        for i in range(m+1):
            for k,v in adv(seq[i],seq[m-i]).items(): accum(out,k,v)
        for k,v in out.items():
            if d(k):
                g=(k[0]*v[0]+k[1]*v[1])/d(k)
                v[0] -= k[0]*g
                v[1] -= k[1]*g
            out[k] = (-one/(m+1))*v
        return out
    u,w,v,h=[u0],[u0],[{}],[{}]
    for m in range(3):
        U=nextjet(u,m)
        h.append(cut(nextjet(w,m),True))
        u.append(U); w.append(cut(U,False)); v.append(cut(U,True))
    # For each sine/cosine choice, contract the quadratic form on the two
    # initial vertical amplitudes later. Both need just one horizontal run.
    def flux(m,terms):
        coeff=np.zeros(7,dtype=typ)
        for X,Y in terms:
            for i in range(m+1):
                for j in range(m-i+1):
                    for k,V in adv(X[j],Y[m-i-j]).items():
                        U=w[i].get((-k[0],-k[1]))
                        if U is None: continue
                        f=(-1)**(1+(m+1)//2)*root(d(k))
                        coeff += f*np.array([U[0]*V[0]+U[1]*V[1],
                            -U[2]*V[2], -U[2]*V[3]-U[3]*V[2], -U[3]*V[3],
                            U[4]*V[4], U[4]*V[5]+U[5]*V[4], U[5]*V[5]],dtype=typ)
        return coeff
    first=[(w,h),(h,w)]
    full=[(w,v),(v,w),(v,v)]
    return [flux(1,first),flux(3,first),flux(3,full)]

def parts(row,j,rho):
    return row[0], row[j]+rho*row[j+1]+rho**2*row[j+2]

base=jets((1,0),(1,1),4,1,1,True)
for row,ref in zip(base,(0,heat,heat+corr+hh)):
    h,v=parts(row,1,1)
    assert S.simplify(h+(5+r)*v-ref)==0

ratios=sorted({Fraction(a,b) for b in range(1,13) for a in range(-2*b,3*b+1)},
              key=lambda x:(abs(x.numerator)+x.denominator,abs(x-1),x))
found=set()
for p,q in [((1,0),(1,1)),((2,0),(2,1)),((1,0),(2,1)),((1,1),(2,0)),
            ((1,1),(2,1)),((2,0),(1,2)),((2,1),(2,2)),((2,1),(3,0))]:
    d=lambda k: k[0]**2+k[1]**2
    lo=max(d(p),d(q),d((p[0]-q[0],p[1]-q[1])))
    hi=d((p[0]+q[0],p[1]+q[1]))
    for N2 in sorted({lo,hi-1,(lo+hi)//2} & set(range(lo,hi))):
        for A,B in [(1,1),(1,2),(2,1),(1,4),(4,1)]:
            if len(found)==2: break
            rows=jets(p,q,N2,A,B)
            for j in (1,4):
                for rat in ratios:
                    z=float(rat)
                    a,v=parts(rows[0],j,z)
                    if abs(v)<1e-10 or -a/v<=0: continue
                    X=-a/v
                    vals=[c+X*e for c,e in (parts(row,j,z) for row in rows[1:])]
                    if min(map(abs,vals))<1e-8 or vals[0]*vals[1]>=0: continue
                    tag=int(np.sign(vals[0]))
                    if tag in found: continue
                    ex=jets(p,q,N2,A,B,True)
                    z=S.Rational(rat.numerator,rat.denominator)
                    a,v=parts(ex[0],j,z)
                    X=S.radsimp(-a/v).expand()
                    val=[S.radsimp(c+X*e).expand() for c,e in
                         (parts(row,j,z) for row in ex[1:])]
                    assert X.is_positive and [S.sign(u) for u in val]==[tag,-tag]
                    print("fixed data p,q,N²,A,B,phase,rho:",p,q,N2,A,B,
                          "sine" if j==1 else "cosine",rat)
                    print("X=L²:",X,"; heat and full t³ coefficients:",val)
                    found.add(tag)
print("fixed-data reversal orientations found:",sorted(found))
```
