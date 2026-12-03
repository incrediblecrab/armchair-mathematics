```python
from sympy.polys.rings import ring
from sympy import ZZ

# Try to rule out the cheap target on the entire six-clique family:
# 2H = sum_i w_i(w_i-1)/d_i + sum_i 4 w_i w_{i+1}/(d_i+d_{i+1}),
# where H <= R edge by edge. Clear only positive denominators.
S, u, v, s, t, C, D = ring("u,v,s,t,C,D", ZZ)
one = S.one

def harmonic_certificate(w, target2, label):
    z = (S.zero,) + w + (S.zero,)
    deg = [z[i]+z[i+1]+z[i+2]-1 for i in range(6)]
    terms = [(a*(a-1), h) for a,h in zip(w,deg)]
    terms += [(4*a*b,h+j) for a,b,h,j in zip(w,w[1:],deg,deg[1:])]
    p, q = -target2, one
    for num, den in terms:
        p, q = p*den + q*num, q*den
    neg = [(m,int(a)) for m,a in p.items() if a<0]
    print(label, "terms",len(p),"negative",len(neg),
          "constant",p.get((0,)*6,0),
          "minimum coefficient",min(p.values()),
          "first negative terms", sorted(neg,key=lambda pair:sum(pair[0]))[:3],
          flush=True)
    return not neg

w = tuple(x+1 for x in (u,v,C,D,s,t))
strong = harmonic_certificate(w, w[0]+w[1]+w[4]+w[5], "2H-(k+l)")
if not strong:
    # By reversal assume k=a+b <= l=e+f. These three charts cover
    # every possible ordering of b,e,k with positive endpoint cells.
    for case in range(3):
        if case==0:
            e=1+u; b=e+v; k=b+1+s; l=k+t   # e <= b < k
        elif case==1:
            b=1+u; e=b+v; k=e+1+s; l=k+t   # b <= e < k
        else:
            b=1+u; k=b+1+s; e=k+v; l=e+1+t # b < k <= e
        harmonic_certificate((k-b,b,C+1,D+1,e,l-e),2*k,"2H-2k chart "+str(case))

# All-parameter check of the closest tuned asymmetric slice, not just samples.
# Write T for the common triple total: (1,T-3,2,1,T-2,1), T >= 4.
# At x=T-1/T, certify lambda_2+1 < x < H using univariate coefficient signs.
U, z = ring("z", ZZ)
T = z+4
w = (U.one,T-3,2*U.one,U.one,T-2,U.one)
pad = (U.zero,)+w+(U.zero,)
ds = [sum(pad[i:i+3])-1 for i in range(6)]
X, Y = T*T-1,T
p = [U.one, X-Y*w[0]]
for a,b in zip(w,w[1:]):
    p.append((X-Y*b)*p[-1]-Y*Y*a*b*p[-2])
print("Y^j P_j(X/Y), coefficients in ascending powers of z=T-4:")
for j,f in enumerate(p):
    print(j,[int(f.get((i,),0)) for i in range(f.degree()+1)])
terms=[(a*(a-1),h) for a,h in zip(w,ds)]
terms += [(4*a*b,h+j) for a,b,h,j in zip(w,w[1:],ds,ds[1:])]
num,den=-2*X,Y
for a,b in terms:
    num,den=num*b+den*a,den*b
print("2(H-x) numerator, ascending coefficients:",
      [int(num.get((i,),0)) for i in range(num.degree()+1)])
print("denominator: T times product(d_i) times product(d_i+d_{i+1})")

# For arbitrary fixed outside and bridge cells, determine the exact first-order
# gap coefficient under matched triple totals. Substitute x=T+y/T in P6(x).
# The order-T^2 splitting polynomial has two roots, for the two eigenvalues
# near T. Print its coefficients without any numerical root fitting.
import sympy as sp
a,c,d,f,y,T = sp.symbols("a c d f y T")
# With x=T+y/T each isolated triple's cubic is
# x^2(x-T)+ac(x+b); its endpoint pair's minor is x(x-(a+b)).
# Joining the triples subtracts cd times the product of those two pair minors.
def leading_half(A,C):
    return sp.expand((T+y/T)**2*(y/T)+A*C*(T+y/T+T-A-C)).coeff(T,1)
def leading_pair(C):
    return sp.expand((T+y/T)*(C+y/T)).coeff(T,1)
F=leading_half(a,c)*leading_half(f,d)-c*d*leading_pair(c)*leading_pair(d)
print("matched-triple splitting polynomial:",sp.collect(sp.expand(F),y))
print("root discriminant / 4:",sp.factor(sp.discriminant(F,y)/4))
```
