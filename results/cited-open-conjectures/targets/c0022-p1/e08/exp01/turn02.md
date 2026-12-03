```python
import sympy as S

# Look for a parameter-independent certificate for reconstructed parents.
# X_j = 1-u_{2j} = 1-U_j^H, and lambda = theta_1/k.
# Suppose the half-graph deficits X_j have nonincreasing increments.
m, j, a, z = S.symbols("m j a z", positive=True)
a0 = (m-1)/m
a1 = (2*m-1)**2/(4*m**2)

# Concavity gives X_j >= (j/m) X_m. Thus the even endpoint 2m
# beats all earlier even distances. For odd distances 2j+1 <= 2m-3,
# strict monotonicity of the cosines gives 1-u_{2j+1} > X_j.
h = S.symbols("h", nonnegative=True)
early = S.expand((4*m*j-(2*j+1)**2).subs(m,j+2+h))
assert early == 4*j*(h+1)-1 or S.expand(early-4*j*(h+1)+1)==0
print("Early odd comparison margin, m=j+2+h:", early, "(j>=1, h>=0)")

# Only d=2m+1, i=2m-1 is left. Write a=X_{m-1}/X_m.
# If a>=a1 then 2m already beats 2m-1. Otherwise a0<=a<=a1.
# At the terminal odd layer u_{2m+1}=U_m/lambda, so X_m<=1+lambda
# and (1-u_{2m+1})/X_m <= 2/(1+lambda).
# The exact Gram identity is 1-lambda^2=(1-1/k)X_1.
# Concavity also gives X_1 <= X_m[1-(m-1)(1-a)].
# Combining these gives lambda > (m-1)(1-a).
# The following positive margin is therefore sufficient for R_{2m+1}>R_{2m-1}.
P = (2*m+1)**2*a*(1+(m-1)*(1-a))-2*(2*m-1)**2
print("a1-a0 =", S.factor(a1-a0))
print("Second derivative in a =", S.factor(S.diff(P,a,2)))
assert S.factor(S.diff(P,a,2) + 2*(m-1)*(2*m+1)**2)==0
for label, endpoint in (("lower",a0),("upper",a1)):
    value=S.factor(P.subs(a,endpoint))
    num, den = S.fraction(S.factor(value.subs(m,z+2)))
    assert all(c>0 for poly in (num,den) for c in S.Poly(poly,z).all_coeffs())
    print(label, "endpoint margin =", value, "; positive for every integer m>=2")

# A diameter-two half H is strongly regular. Its normalized second gap
# equals (eta_1+1)/b_1 = -1/(eta_min+1), from the SRG eigenvalue equation.
K, ell, mu, r, s = S.symbols("K ell mu r s")
assert S.expand((r*s+r+s+1).subs(r*s,mu-K).subs(r+s,ell-mu)
                + K-ell-1)==0
print("For SRG halves the increments are nonincreasing whenever eta_min<=-2.")

# A noncomplete connected SRG has eta_min<-1 (it contains an induced P3).
# If eta_min>-2 it cannot be integral. Its two nontrivial eigenvalues
# are quadratic conjugates of equal multiplicity. Their sum is the integer
# -2K/(v-1) in (-2,0), hence -1. SRG pair-counting now forces v=4mu+1.
v = 4*mu+1
KK = 2*mu
ll = mu-1
assert S.expand((v-KK-1)*mu-KK*(KK-ll-1))==0
print("Exceptional SRG least eigenvalue =", (-1-S.sqrt(1+4*mu))/2,
      "; >-2 forces mu=1, v=5, K=2, i.e. C5.")

# Enumerate the exceptional half's parent valencies up to K+1; PSD
# excludes K+1. Exact comparisons include the odd interior distance.
eta1=(S.sqrt(5)-1)/2
etamin=(-S.sqrt(5)-1)/2
for k in range(2,4):
    t=k*(k-1)//2
    if S.sign(k+t*etamin)<0:
        print("C5 rejects k =",k,"by PSD")
        continue
    C=[0,1,t]
    C.append(k-t*1//(k-C[-1]))   # b_1^H=1
    C.append(t*1//C[-1])         # c_2^H=1
    C.append(k)                  # b_2^H=0
    assert C==[0,1,1,1,1,2]
    theta=S.sqrt(k+t*eta1)
    assert S.simplify(theta**2-((1+S.sqrt(5))/2)**2)==0
    theta=(1+S.sqrt(5))/2
    U=[S.Integer(1),theta/k]
    for i in range(1,len(C)-1):
        U.append(S.simplify((theta*U[-1]-C[i]*U[-2])/(k-C[i])))
    assert S.simplify(theta*U[-1]-C[-1]*U[-2])==0
    R={i:S.radsimp(i*i*(1-U[1])/(1-U[i])).expand() for i in (3,4,5)}
    print("C5 -> C10:", "backward numbers",C[1:], "scores",R)
    print("Exact signs R3-R4, R3-R5:",[S.sign(R[3]-R[e]) for e in (4,5)])
    assert all(S.sign(R[3]-R[e])==-1 for e in (4,5))
```
