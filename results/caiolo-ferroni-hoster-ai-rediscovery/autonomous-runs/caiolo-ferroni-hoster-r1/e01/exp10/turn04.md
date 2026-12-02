```python
import sympy as s
from math import comb

k,z,w,y,P,L,v,u = s.symbols("k z w y P L v u")
def Z(t):
    return s.Matrix([[1,P*t,L*t**2,t**3], [0,1,v*t,t**2],
                     [0,0,1,t], [0,0,0,1]])

N = Z(-1).inv()*Z(-z)-s.eye(4)
T = sum(s.prod(k-i for i in range(j))*(N**j)[0,3]/s.factorial(j)
        for j in (1,2,3))
# x=(y-1)/(y+1); f(k,y)=T(k,x)/(1-x)^3.
f = s.expand(sum(c*(y-1)**i*(y+1)**(3-i)/8
                 for (i,),c in s.Poly(T,z).terms()))

def E(p):
    vals = [p.subs(k,i+1) for i in range(s.degree(p,k)+1)]
    out = 0
    for j in range(len(vals)):
        out += vals[0]*((w-1)/2)**j
        vals = [b-a for a,b in zip(vals,vals[1:])]
    return s.expand(out)

A,B,C,D = P*v, P*v-P-L, P*v-L-2*P+3, L-1
K = A*w*w+2*B*y*w+C*y*y-D
assert s.expand(8*E(f)-(1+w)*K) == 0
assert s.expand(K.subs(w,1)-(4+2*(P-3)*(1+y)+C*(1+y)**2)) == 0
assert s.expand(K.subs(w,-1)-(4+2*(P-3)*(1-y)+C*(1-y)**2)) == 0
assert s.expand(s.discriminant(K,w)/4 -
                ((1-y*y)*A*D+y*y*((P-L)**2+4*(P*L-A)))) == 0
print("Single-block transform, both endpoints and discriminant: exact identities.",flush=True)

for typ,sub in [
    ("U",{P:u+4,L:(u+4)*(u+3)/2,v:u+3}),
    ("PG",{P:(u+2)**2+u+3,L:(u+2)**2+u+3,v:u+3})]:
    positives = [s.Poly(p.subs(sub),u) for p in (A,B,A-B,C,D,P-3,P*L-A)]
    assert all(p.eval(0)>0 and min(p.all_coeffs())>=0 for p in positives)
    print(typ,"A,B,A-B,C,D,P-3,PL-A:",[s.factor(p.as_expr()) for p in positives],flush=True)

# Verify the product rule for E on the generating basis (1+h)^(k-1):
# its E-transform is 1/(1-h*(w-1)/2). Multiplying two basis series
# replaces h by h+j+h*j. The derivative product rule sums geometrically.
h,j = s.symbols("h j")
W = (w-1)/2
den = (1-h*W)*(1-j*W)
assert s.expand(den-(w*w-1)*h*j/4 - (1-(h+j+h*j)*W)) == 0
print("Diamond product identity: verified as a formal generating-series identity.",flush=True)

def diamond(p,q):
    return s.expand(sum((w*w-1)**i*s.diff(p,w,i)*s.diff(q,w,i)/s.factorial(i)**2
                        for i in range(min(s.degree(p,w),s.degree(q,w))+1)))

def block(P0,L0,v0):
    return s.expand(((1+w)*K/8).subs({P:P0,L:L0,v:v0}))

U,PG = block(4,6,3),block(7,7,3)
Q = diamond(diamond(U,PG),PG)
S,rem = s.div(Q,1+w,w)
assert rem == 0 and s.Poly(S,w,y).total_degree()==s.degree(S,w)==8
t = s.Symbol("t")
H = s.Poly(sum(2*c*(1+t)**i*(1-t)**(8-i)
               for (i,),c in s.Poly(S.subs(w,y),y).terms()),t)
assert H.all_coeffs()[::-1] == [192,37472,743963,3741487,6263486,3741487,743963,37472,192]
print("(a,b,n,q)=(1,2,4,2), two diamond products and diagonal, H* =",H.as_expr())
```
