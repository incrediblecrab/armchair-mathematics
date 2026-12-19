```python
from math import comb
from fractions import Fraction
import sympy as s

# Look for a short all-h root certificate: pull L=-16*Gamma(-1/4)
# back through the last few pair insertions in the gamma basis.
# At grade k, basis j is (yz)^(2j)*(y^2+z^2)^(k-2j).
n = s.symbols("n")
def pull(L):
    out = {}
    for k in range(5):
        a = 2*n + 1 - 2*k
        for j in range(k//2+1):
            p, q = 2*j, k-2*j
            terms = [(k,j-1,comb(p,2)), (k,j,4*p*q+3*k), (k,j+1,8*q*(q-1)),
                     (k+1,j,a+(a+1)*p), (k+1,j+1,4*(a+1)*q),
                     (k+2,j+1,a*(a-1)/2)]
            out[k,j] = s.expand(sum(w*L[K,J].subs(n,n+1)
                                    for K,J,w in terms if (K,J) in L))
    return out

L = {(4,j):s.Integer(w) for j,w in enumerate((-16,4,-1))}
for length in range(1,8):
    L = pull(L)
    bad = []
    for (k,j), pol in L.items():
        # A grade-k prefix exists only at n>=k; the output row needs n+length>=4.
        lower = max(k,4-length)
        q = s.Poly(pol.subs(n,n+lower),n)
        if q.is_zero or q.TC()<=0 or min(q.all_coeffs())<0:
            bad.append(((k,j),s.factor(pol)))
    print("tail length",length,"obstructions",bad)
    if not bad:
        print("positive pullback, factored by prefix grade/index:")
        for key,pol in L.items():
            print(key,s.factor(pol))
        break

# Compute the three distinct mode series at grade 4. In P=y+z, Q=y-z
# store P^(2k-2j) Q^(2j), up to exchange of P,Q (no doubling of the center).
z = s.symbols("z")
def op(f,c0,c1=0,c2=0):
    d = z*f.diff(z)
    return s.cancel(c0*f+c1*d+c2*z*d.diff(z))
G = {(0,0):s.Integer(1)}
for k in range(1,5):
    for j in range(k//2+1):
        drive = 0
        for step in (1,2):
            m = k-step
            if m<0: continue
            for r in range(m+1):
                f = G[m,min(r,m-r)]
                a = 2*n+1-2*m
                if step == 1 and j-r in (0,1):
                    w = a/2 + (-1)**(j-r)*(a+1)*(2*m-4*r)/4
                elif step == 2 and j-r in (0,1,2):
                    w = (1,-2,1)[j-r]*a*(a-1)/32
                else:
                    continue
                q = s.Poly(w,n)
                drive += op(f,*(q.nth(i) for i in range(3)))
        lam = ((2*k-4*j)**2+2*k)//2
        G[k,j] = s.cancel(z*drive/(1-lam*z))
for j in range(3):
    f = G[4,j]
    print("grade 4 mode",j,"denominator:",s.factor(s.denom(f)))
def pole(f,b,m):
    return s.cancel((1-b*z)**m*f).subs(z,s.Rational(1,b))
A = pole(G[4,0],36,1)
B = pole(G[4,1],21,2)
print("A_4(h)/36^h limit",A,"B_4(h)/(h*21^h) limit",B)
# For P^8+Q^8, P^6Q^2+P^2Q^6, P^4Q^4 coefficients A_h,B_h,C_h,
# g1^2-36*g0*g2 = 64*(36*B_h^2-48*A_h*C_h-8*C_h^2).
print("limit (R_h-9)/(h^2*(49/144)^h):",s.factor(9*(B/A)**2))
```
