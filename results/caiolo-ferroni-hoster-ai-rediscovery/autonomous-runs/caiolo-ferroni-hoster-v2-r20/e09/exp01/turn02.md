```python
from itertools import product
import sympy as sp

q,t = sp.symbols("q t")
expand = sp.expand
ranks = [[(d,r-d) for d in range(3) if 0 <= r-d <= 3] for r in range(6)]

def inversion(Y, hasK):
    # f_T rows in (1,n,L,I); a fixed quotient flag contributes one graph-map
    # multiplicity for each successive pair, including the two endpoints.
    f = []
    for m in range(16):
        rs = [0]+[r for r in range(1,5) if m>>(r-1)&1]+[5]
        row = [0]*4
        for ch in product(*(ranks[r] for r in rs)):
            if (2,0) in ch and not hasK:
                continue
            edges = list(zip(ch,ch[1:]))
            if any(d>D or a>b for (d,a),(D,b) in edges):
                continue
            ds,ts = zip(*ch)
            k = Y if (1,0) in ch else q+1 if 1 in ds else 1
            j = int(1 in ts)+2*int(2 in ts)
            row[j] += k*q**sum((D-d)*a for (d,a),(D,b) in edges)
        f.append(row)
    def W(s):
        raw = [sum((-1)**m.bit_count()*f[m][i] for m in range(16) if (s&m)==s)
               for i in range(4)]
        a,b,c,d = raw
        return sp.Matrix(list(map(expand,(a+b+c+d,b+d,c+d,d))))
    A,W1,W2,W3,W13 = map(W,(0,1,2,4,5))
    P,R = W1-A,W3-A
    return A,P,R,P+(W2-A)+R,W13-W1-W3+A

def summary(p):
    p = sp.Poly(p,q)
    shift = p.shift(2)
    return (p.degree(),min(shift.all_coeffs()),shift.nth(0))

# Write u=n-1, v=L-1, h=I-n-L+1. For a spanning quotient:
# v>=u: the point-line incidence matrix times its transpose is positive
# definite (all off-diagonals 1, all diagonal entries >=2).
# h<=binom(u,2), by summing k-1<=binom(k,2) over the secants.
# h<=q*v, by taking only secants not through one fixed point in sum(k-1).
# h>=u-1: start with a triangle; every added point increases h by its
# number of distinct lines to the old set minus one, hence by at least 1.
# v+h=I-n <= (u+1)*min(q,u-1), by counting secants through each point.
for label,Y,K in (("0",0,False),("1",1,False),("2",2,True),("full",q+1,True)):
    A,P,R,B,C = inversion(Y,K)
    assert list(A[:3]) == [0,0,0] and list(P[:2]) == [0,0] and R[0]==0
    a = A[3]
    # Flag gap = j*u*v+k*v^2+e*u*h+m*v*h+o*h^2-p*h.
    j,k = P[2]*R[1], P[2]*R[2]
    e = P[3]*R[1]-a*C[1]
    m = P[2]*R[3]+P[3]*R[2]-a*C[2]
    o,p = P[3]*R[3]-a*C[3],a*C[0]
    # Using 2h<=uv and 0<=h/v<=q reduces the three terms involving
    # j,e,p to checking the endpoints of one affine function.
    flag = [2*j-p,2*j+2*q*e-p,k,m,o,p]
    # S=qB-2A-q^2 C>0 implies B^2>8AC, since
    # q^2(B^2-8AC)=S*(qB+2A+q^2 C)+(2A-q^2 C)^2.
    s0,s1,s2,s3 = q*B-2*A-q*q*C
    g = s3-s2
    # If g>=0 and s2<=0, then S >=
    # s0+s1*u+g*(u-1)+s2*(u+1)*min(q,u-1).
    # This is concave up to u=q+1 and affine thereafter.
    disc = [-s2,g,s1+g+q*s2,s0+2*s1+g+3*s2,
            s0+(q+1)*s1+q*g+q*(q+2)*s2]
    for name,cert in (("flag",flag),("disc",disc)):
        print(label,name,"(degree, min shifted coefficient, value at 2):",
              [summary(vv) for vv in cert],flush=True)
        for i,vv in enumerate(cert):
            if summary(vv)[1]<0:
                print("inspect",label,name,i,sp.factor(vv),flush=True)

# Check that the certificates are affine in y where K is eligible: only A,
# R and B vary, not P or C, so both endpoint tests extend to every 2<=y<=q+1.
y = sp.Symbol("y")
A,P,R,B,C = inversion(y,True)
print("y degrees A,P,R,B,C:",
      [max(sp.degree(z,y) for z in row) for row in (A,P,R,B,C)])

# Sharpness candidate: odd q, use all q affine points on each of (q+1)/2
# parallel quotient lines and no quotient infinity points; keep Y full.
A,P,R,B,C = inversion(q+1,True)
t = (q+1)/2
n,L,I = q*t,q*q+t,q*(q+1)*t
basis = sp.Matrix([1,n-1,L-1,I-n-L+1])
aa,bb,cc = [expand(row.dot(basis)) for row in (A,B,C)]
print("parallel lines: (degree, leading coefficient) of A,B,C:",
      [(p.degree(),p.LC()) for p in map(lambda v:sp.Poly(v,q),(aa,bb,cc))])
print("limit B^2/(4AC):",sp.limit(bb**2/(4*aa*cc),q,sp.oo))
print("q=5 partial-plane check: A,B,C,Delta =",
      [v.subs(q,5) for v in (aa,bb,cc,bb**2-4*aa*cc)])
```
