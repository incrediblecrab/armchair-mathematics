```python
from fractions import Fraction as F
from math import comb
from collections import Counter
import sympy as sp

# Regenerate small-size bounds rather than treating the unavailable n=4,6
# witness lists as replayed. First isolate exactly which axial slabs need them.
def invbern(d):
    m = sp.Matrix(d+1, d+1, lambda i,j:
        comb(d,j)*sp.Rational(i,d)**j*(1-sp.Rational(i,d))**(d-j))
    return [[F(v) for v in row] for row in m.inv().tolist()]

I4, I2 = invbern(4), invbern(2)

def positive(grid):
    a = [[sum(c*row[j] for c,row in zip(weights,grid))
          for j in range(3)] for weights in I4]
    return all(sum(v*w for v,w in zip(row,weights)) >= 0
               for row in a for weights in I2)

for n in (4,6):
    p = F(comb(n,n//2),2**n)
    beta, alpha = n*p, F(n,n-1)*p
    U = n/beta**2-1
    slope = {4:F(9,14), 6:F(4,5)}[n]
    assert beta > slope and (beta-slope)**2 >= slope**2*(1+U)

    # h in (0,1]: d_i=1-a_i, e=sum d_i^2, T=sum ||t_i||^2 <= 2h-e.
    # Conditional on R_n=0, E A^2=(ne-h^2)/(n-1) and E Y^2<=nT/(n-1).
    # On R_n!=0, |A| >= 2-h and E[|A|;R_n!=0]=beta-p*h.
    # Use sqrt(z)<=h+(z-h^2)/(2h) on the balanced shell, and use
    # sqrt(A^2+uY^2)<=|A|+uY^2/(2(2-h)) on the other shells.
    # The excess over beta, divided by u, is thus bounded by
    # -alpha*(h^2-e)/(2*h*U)
    # + (2h-e)/2 * (alpha/h+(1-alpha)/(2-h)).
    # It is affine in e; its endpoints are e=h^2 and e=h^2/n.
    # At h=0 the bound follows directly from collinearity.
    h = sp.symbols("h")
    for v in (F(1), F(1,n)):
        # e=v*h^2. Multiply (slope - bound) by positive 2*(2-h).
        diff = (2*(2-h)*slope + alpha*h*(1-v)*(2-h)/U
                -(2-v*h)*(alpha*(2-h)+(1-alpha)*h))
        vals = [F(diff.subs(h,sp.Rational(i,2))) for i in range(3)]
        coeff = [sum(w*z for w,z in zip(row,vals)) for row in I2]
        assert min(coeff)>=0
        print("n",n,"h<=1, e/h^2 =",v,"Bernstein margins",*[str(z) for z in coeff])

    # Else replay the optimized smoothing square construction from n=8.
    # For 1<=h<=2, record failed/undecided slabs separately at width 1/16.
    # An auxiliary square failure is not a protocol.
    stats, retained = Counter(), []
    for k in range(n-1):
        atoms = sorted([(abs(2*j-k), 1 if 2*j>=k else -1,F(comb(k,j),2**k))
                        for j in range(k+1)], key=lambda z:z[0]+F(z[1],2))
        knots = [(c,s) for c,s,w in atoms]+[(n,0)]
        pieces = 16 if k==n-2 else 1
        for g in range(pieces):
            r0,r1=F(g,pieces),F(g+1,pieces)
            if k+r1*r1<=beta**2:
                stats["Jensen slabs"]+=1
                continue
            bad = None
            for i,((c,s),(e,v)) in enumerate(zip(knots,knots[1:])):
                stack=[(r0,r1,F(0),F(1),0)]
                while stack:
                    a,b,l,z,d=stack.pop()
                    grids=[[],[]]
                    for ii in range(5):
                        r=a+(b-a)*ii/4
                        D=n-(k+r)**2/n
                        rows=[[],[]]
                        for jj in range(3):
                            t=l+(z-l)*jj/2
                            tau=c+s*r+t*(e-c+(v-s)*r)
                            V=sum(w*(tau*tau-(A+B*r)**2) for A,B,w in atoms[:i+1])
                            L=tau*sum(w for A,B,w in atoms[:i+1])+sum(
                                w*(A+B*r) for A,B,w in atoms[i+1:])
                            rows[0].append(beta**2*(D+V)-D*L**2)
                            rows[1].append(V-U*D)
                        for G,row in zip(grids,rows): G.append(row)
                    if any(positive(G) for G in grids):
                        stats["certified leaves"]+=1
                        continue
                    if any(grids[0][ii][jj]<0 and grids[1][ii][jj]<0
                           for ii in range(5) for jj in range(3)):
                        bad="negative"
                    elif d==7:
                        bad="undecided"
                    if bad: break
                    rm,tm=(a+b)/2,(l+z)/2
                    stack.extend((a0,b0,l0,z0,d+1)
                                 for a0,b0 in ((a,rm),(rm,b))
                                 for l0,z0 in ((l,tm),(tm,z)))
                if bad: break
            if bad:
                retained.append((str(n-k-r1),str(n-k-r0),bad))
            else:
                stats["optimized slabs"]+=1
    print("n",n,"slab replay:",dict(stats))
    print("Remaining (h_low,h_high,reason):",retained,flush=True)
```
