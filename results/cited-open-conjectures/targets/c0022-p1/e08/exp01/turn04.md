```python
import sympy as S

# Cover unbounded families that a finite catalogue cannot exhaust:
# can a graph with negative classical base b=-q, q>=2, even be a half?
q, K, A, N, M, T, Y = S.symbols("q K A N M T Y", positive=True)
z, h, v, w = S.symbols("z h v w", nonnegative=True)

def cert(label, expr, variables, strict=True):
    num, den = S.fraction(S.factor(expr))
    for f in (num, den):
        assert all(c >= 0 for c in S.Poly(f, *variables).coeffs()), (label, f)
    origin = dict.fromkeys(variables, 0)
    assert den.subs(origin) > 0
    assert num.subs(origin) > 0 if strict else num.subs(origin) >= 0
    print(label, ":", S.factor(expr))

# Let L=1+b_1^H/q. The classical eigenvalue with index 1 is -L
# (it need not be the second eigenvalue). PSD forces k>=tL,
# where t=c_2(parent)>=1. Consequently K=(k/t)(k-1)>=L(L-1).
L, t, e = S.symbols("L t e", positive=True)
assert S.simplify((t*L+e)*(t*L+e-1)/t-L*(L-1) -
                  ((t-1)*L**2+e*(2*L-1/t)+e**2/t)) == 0
print("Necessary condition: K >= (1+b1/q)*(b1/q).")

# Classical formulas, with [j]=1-q+q^2-...+(-q)^(j-1), alpha=-A.
# Y=c_2^H=(q-1)(A-1)>=1, so A>1.
br = lambda j: sum((-q)**i for i in range(j))
c = lambda j: br(j)*(1-A*br(j-1))
assert S.expand(c(2)-(q-1)*(A-1)) == 0
Asub = 1+Y/(q-1)
c3 = S.factor(c(3).subs(A,Asub))
c4 = S.factor(c(4).subs(A,Asub))
assert S.expand(c3-(q*q-q+1)*(q+Y)) == 0
assert S.expand(c4.subs(Y,1)-(q*q+1)*(q**3-q*q+1)) == 0
# [m]=1-q[m-1]; b1=([m]-1)(beta+A), K=[m]*beta.
beta = S.symbols("beta")
assert S.expand((M*(beta+A)-1)+(1+(1-q*M-1)*(beta+A)/q)) == 0

# Odd m>=3: N=[m]>=q^2-q+1>=3. Thus
# b1=(N-1)(K/N+A)>2K/3, and K>=c3>=q^3+1>=9q^2/4.
b1odd = (N-1)*(K/N+A)
cert("odd: 3N*(b1-2K/3)", S.cancel(3*N*(b1odd-2*K/3)).subs(N,3+h),
     (K,A,h),strict=False)
cert("odd: c3-(q^3+1)", (c3-q**3-1).subs({q:2+z,Y:1+w}),
     (z,w),strict=False)
cert("odd: 4(q^3+1)-9q^2", (4*(q**3+1)-9*q**2).subs(q,2+z),
     (z,),strict=False)
# Hence (b1/q)^2 >= K, contradicting the necessary condition since b1>0.

# Even m>=4: M=[m-1]>=3 and [m]=-T, T=qM-1>0.
# K>=c_m=T(AM-1)>2AT. Thus b1=(1+1/T)(K-AT)>K/2.
cm = T*(A*M-1)
cert("even: (c_m-2AT)/T", S.cancel((cm-2*A*T)/T).subs({M:3+h,A:1+v}),
     (h,v),strict=False)  # strictly positive because v=A-1>0
b1even = (1+1/T)*(K-A*T)
assert S.cancel(b1even-(-T-1)*(-K/T+A)) == 0
cert("even: 2T*(b1-K/2) at K=2AT+w",
     S.cancel(2*T*(b1even-K/2)).subs(K,2*A*T+w), (T,A,w),strict=False)
cert("even: c4-4q^2", (c4-4*q*q).subs({q:2+z,Y:1+w}), (z,w))
# Now K>=c4>4q^2, so (b1/q)^2>K, again impossible.
print("Negative classical base: no parent at any diameter m>=3, without parameter caps.")

# Numerical instances are exact independent checks using just the input arrays
# and Jacobi determinants. Do not rely on the symbolic exclusion in this loop.
def psd(b,c,k,t):
    B=b+[0]; C=[0]+c
    f,g=1,k
    for i in range(1,len(B)):
        f,g=g,(k+t*(b[0]-B[i]-C[i]))*g-t*t*B[i-1]*C[i]*f
        if g<0 or (g==0 and i<len(b)): return False
    return True

for name,m,Q,alpha,be in [
    ("Witt M23",3,2,-2,5), ("Witt M24",3,2,-4,10),
    ("extended ternary Golay",3,2,-3,8),
    ("triality 3D4(3)",3,3,S.Rational(-3,2),12),
    ("Hermitian forms (4,2)",4,2,-3,-17),
    ("Hermitian forms (5,2)",5,2,-3,31),
]:
    g=lambda j: (1-(-Q)**j)//(1+Q)
    b=[(g(m)-g(i))*(be-alpha*g(i)) for i in range(m)]
    c=[g(i)*(1+alpha*g(i-1)) for i in range(1,m+1)]
    assert all(int(x)==x and x>0 for x in b+c)
    b,c=list(map(int,b)),list(map(int,c))
    K0=b[0]; L0=1+S.Rational(b[1],Q)
    assert L0*(L0-1)>K0
    cand=[k for k in range(2,K0+1) if k*(k-1)%K0==0]
    survivors=[k for k in cand if psd(b,c,k,k*(k-1)//K0)]
    assert not survivors
    print(name, "K =",K0, "spectral obstruction L(L-1)-K =",L0*(L0-1)-K0,
          "integral k tested =",len(cand),"PSD survivors =",survivors)
```
