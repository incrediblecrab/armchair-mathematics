```python
from math import gcd, prod
from fractions import Fraction
from sympy import factorint, integer_nthroot, Poly, symbols

# Certify that both height-10^18 radical survivors actually occur at conductors
# in the requested catalogue range, without treating constructed models as data rows.
z = symbols("z")
def certify(model, expected, kodaira_at_2):
    a1,a2,a3,a4,a6 = model
    b2 = a1*a1 + 4*a2
    b4 = a1*a3 + 2*a4
    b6 = a3*a3 + 4*a6
    b8 = (b2*b6-b4*b4)//4
    c4 = b2*b2-24*b4
    delta = -b2*b2*b8-8*b4**3-27*b6*b6+9*b2*b4*b6
    roots = sorted(map(int, Poly(z**3+b2*z*z+8*b4*z+16*b6,z).ground_roots()))
    assert len(roots)==3
    x,y,w = roots
    g = gcd(y-x,w-y)
    a,b = sorted(((y-x)//g,(w-y)//g))
    c = a+b
    assert (a,b,c)==expected and gcd(a,b)==1
    assert c4==g*g*(a*a+a*b+b*b) and 256*delta==g**6*(a*b*c)**2
    assert 4*c4-3*g*g*c*c==g*g*(a-b)**2
    v2 = (delta & -delta).bit_length()-1
    odd_bad = [l for l in factorint(delta) if l!=2]
    assert all(c4%l for l in odd_bad)  # multiplicative, conductor exponent 1
    if kodaira_at_2=="III":
        # Tate's algorithm: singular point at the origin, double tangent y=0;
        # 4|a6 and v2(b8)=2 give type III. v2(delta)<12 proves minimality.
        assert all(t%2==0 for t in model) and a6%4==0 and b8%8==4 and v2<12
        f2 = v2+1-2  # Ogg's formula; type III has two components
    else:
        assert kodaira_at_2=="multiplicative" and c4%2 and v2>0
        f2 = 1
    conductor = 2**f2 * prod(odd_bad)
    assert conductor<=500000
    print("triple, model, 4x roots, gap gcd, c4, v2(delta), f2, conductor:",
          expected,model,roots,g,c4,v2,f2,conductor)

a,b = 2,109*9**5
certify((2,b-a-1,0,-a*b,0),(a,b,a+b),"III")
a,b = 343,3**10
c = a+b
assert (a+c+1)%4==0 and a*c%16==0
certify((1,-(a+c+1)//4,0,a*c//16,0),(a,b,c),"multiplicative")

for s,p,q,k in [(5,23,9,109),(5,9,4,58),(10,3,2,58)]:
    T,U = p**s,k*q**s
    D,b,c = abs(T-U),min(T,U),max(T,U)
    assert gcd(p,q*k)==1 and not integer_nthroot(k,s)[1]
    # Exact Legendre certificate, independent of any previous use of convergence.
    mid = k*(2*q*q)**s
    gaps = mid-(2*p*q-1)**s, (2*p*q+1)**s-mid
    assert min(gaps)>0
    P=D*p*k*q
    print("s,p,q,k, Legendre gaps, P, b^2/P^3, c^2/P^3:",
          s,p,q,k,gaps,P,Fraction(b*b,P**3),Fraction(c*c,P**3))

# A single catalogue aggregate would suffice to remove the reconstruction's
# height condition: for every split model 4*c4 >= 3*g^2*c^2 >= 3*c^2.
H=10**36
print("Sufficient (not verified) integer upper bound for catalogue-wide max c4:",
      (3*(H+1)**2-1)//4)
```
