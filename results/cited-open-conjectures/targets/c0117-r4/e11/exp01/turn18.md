```python
from collections import Counter, defaultdict
from math import comb, factorial, isqrt
import sympy as sp

# Use the OTHER successful allocation, (theta,phi)=(1,0). For a tableau
# first hitting width k at r, let e_r be its endpoint vector at size s,
# y_r=B*Ae_r, and y=sum_r y_r. The marked boundary contribution is
# z_r=(s+1)L H_r + L g_r + (2g-L-q)q_r - H Y_r,
# with q_r=<w,y_r>, Y_r=<y,y_r>. All component vectors are nonnegative.
# Thus Y_r <= Xmax q_r simultaneously for EVERY cohort, where
# Xmax=(s^2-j^2)/(s+j^2), j=k-1, is the real-balanced hook upper bound.
#
# For s>=k^2, g/H>=s-k^2 and q/L>=s-j^2 from bounded-width growth.
# The hook endpoint maximizes the A*Bw/f covector: q/H<=j-1+j/(s-1).
# Hence L/H <= j/(s-j^2) and (L+q)/H <= j, since each of j/(s-1)
# and j/(s-j^2) is <=1/2. This gives a sufficient *uniform* coefficient
# test for all first-hit times, without any stochastic-order assumption.
s,k,x,v = sp.symbols("s k x v", positive=True)
j = k-1
Xmax = (s*s-j*j)/(s+j*j)
N = sp.factor((2*(s-k*k)-j-Xmax)*(s+j*j))
assert sp.expand(N-(s*s-(5*k-3)*s-(2*k*k+k-2)*(k-1)**2)) == 0
poly = sp.Poly(N.subs(s,2*k*k+v).subs(k,x+2),x,v)
assert min(poly.coeffs())>0 and poly.nth(0,0)==0
print("Sufficient numerator:", N.expand().collect(s))
print("N(2*k^2+v,k) at k=x+2:",poly.as_expr())
print("Therefore s>=2k^2 certifies z_r >= (s+1)*L*H_r > 0 for every r.")

def grow(p):
    for i,a in enumerate(p):
        if not i or p[i-1]>a:
            yield p[:i]+(a+1,)+p[i+1:]

def advance(block):
    out=defaultdict(int)
    for p,f in block.items():
        for t in grow(p):
            out[t]+=f
    return out

nmax=32
rows=[{0:{():1}}]
for n in range(1,nmax+3):
    prev=rows[-1]
    row={}
    for width in range(1,n+1):
        block=advance(prev.get(width,{}))
        for p,f in prev.get(width-1,{}).items():
            block[p+(1,)]+=f
        row[width]=block
    assert sum(f*f for block in row.values() for f in block.values())==factorial(n)
    rows.append(row)

def dot(a,b):
    return sum(f*b.get(p,0) for p,f in a.items())

counts=defaultdict(Counter)
for k0 in range(2,nmax+1):
    w=k0-1
    cohorts={}
    for n in range(k0,nmax+1):
        cohorts={r:advance(e) for r,e in cohorts.items()}
        cohorts[n]={p+(1,):f for p,f in rows[n-1][w].items()}
        upper,lower=rows[n][k0],rows[n][w]
        y={p:rows[n+1][k0][p+(1,)]-f for p,f in lower.items()}
        yp={p:rows[n+1][k0+1][p+(1,)]-f for p,f in upper.items()}
        H,L,q,g=dot(upper,upper),dot(lower,lower),dot(lower,y),dot(upper,yp)
        num,den=n*n-w*w,n+w*w
        assert all(z*den<=num*lower[p] for p,z in y.items())
        if n>=k0*k0:
            assert g>=H*(n-k0*k0) and q>=L*(n-w*w)
            assert L+q<=w*H
        coef=(2*g-L-q)*den-H*num
        certified = n>=k0*k0 and n*n-(5*k0-3)*n-(2*k0*k0+k0-2)*w*w>=0
        if certified:
            assert coef>=0
        total=0
        for r,e in cohorts.items():
            ae=advance(e)
            yr={p:ae.get(p+(1,),0) for p in lower}
            hr,gr,qr,Yr=dot(e,upper),dot(e,yp),dot(lower,yr),dot(y,yr)
            zr=(n+1)*L*hr+L*gr+(2*g-L-q)*qr-H*Yr
            assert den*Yr<=num*qr
            assert den*(zr-(n+1)*L*hr-L*gr)>=coef*qr
            for label,flag in (("all marked groups",True),
                               ("polynomial-certified groups",certified),
                               ("exact coefficient-certified groups",coef>=0)):
                if flag:
                    counts[label][(zr>0)-(zr<0)]+=1
            total+=zr
        h1=dot(rows[n+1][k0],rows[n+1][k0])
        h2=dot(rows[n+2][k0],rows[n+2][k0])
        l1=dot(rows[n+1][w],rows[n+1][w])
        assert total+H*dot(yp,yp)-g*g==H*(h2-l1)-h1*(h1-L)

for label,c in counts.items():
    print(label,"through size",nmax,"(negative,tie,positive)",tuple(c[i] for i in (-1,0,1)))
for k0 in (2,3,4,10,21,50,100,1000):
    b=5*k0-3
    D=b*b+4*(2*k0*k0+k0-2)*(k0-1)**2
    n=(b+isqrt(D))//2
    n+=n*n-b*n<(2*k0*k0+k0-2)*(k0-1)**2
    print("k =",k0,"all marked groups certified for s >=",max(k0*k0,n))
```
