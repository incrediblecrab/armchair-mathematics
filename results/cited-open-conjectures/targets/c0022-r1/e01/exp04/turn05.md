```python
import sympy as S

# A single obstruction: write w_j=(v_j(T))_{ss} and let C_h be the
# common-neighbor count for a pair at parent distance h. Detailed balance
# gives k_h*C_h=k_s*w_h. Thus C_2=C_4 iff W below is zero.
x,q,k = S.symbols("x q k")
v2 = x**2-k
v3 = (x*v2-(k-1)*x)/(q+1)
v4 = (x*v3-(k-1)*v2)/(q+1)
W = S.factor((q+1)**2*v4-(k-1)*(k-q-1)*v2)
print("W polynomial:",W)
assert S.expand(W-(x**2-k**2)*(x**2-(k-1))) == 0

# g=[t], J=q^t, G=[r+1-t], k=g+J*G. These are all the local
# parameters needed for the closed walks of lengths two and four at s.
Y,Z,H = S.symbols("Y Z H")
def local(g,J,G,mod):
    K = g+J*G
    c = g+J
    down,up = J*G,J*(G-1)
    h2 = c*(down+up)
    h4 = h2**2 + c*g*down**2 + c*(c+q*J)*up**2
    w2 = h2-K
    scaled_w4 = h4+(q+2-(q+3)*K)*h2+(q+1)*K*(K-1)
    obstruction = h4-(K**2+K-1)*h2+K**2*(K-1)
    assert S.expand(obstruction-scaled_w4+(K-1)*(K-q-1)*w2)==0
    return tuple(S.rem(f,q**m,q).expand() for f,m in
                 [(w2,1),(scaled_w4,mod),(obstruction,mod)])

# Exact polynomial reductions, not q sampled numerically:
# t=1: r>=2 gives G=[r]=1+q+q^2*Y.
# t>=2: g=1+q+q^2*Y, q^t=q^2*Z, G=1+q*H (including G=1).
for label,row,expected in [
    ("t=1, modulo q,q^3,q^3",local(1,q,1+q+q**2*Y,3),(-1,-q**2,-q**2)),
    ("t>=2, modulo q,q^2,q^2",local(1+q+q**2*Y,q**2*Z,1+q*H,2),(-1,q,q))]:
    assert row==expected
    print(label,"for w2, (q+1)^2*w4, W:",row)

# Compact incidence certificate: point-count formula for the cosines.
p,R,z = S.symbols("p R z",positive=True)
Q=p**2
m,K,N = [(v-1)/(Q-1) for v in (R,Q*R,Q*R**2)]
D=m*(1-m/N)
I=lambda z:(R/z-1)/(Q-1)
E=lambda z:(I(z)-m*m/N)/D
O=lambda z:(I(z)-m*K/N)/(p*D)
theta=p*m
ce,co=(z-1)/(Q-1),(Q*z-1)/(Q-1)
A=R/((Q-1)*D)
cert=[
    E(1)-1,O(1)-theta/K,N-m-R*K,
    theta*E(z)-ce*O(z/Q)-(K-ce)*O(z),
    theta*O(z)-co*E(z)-(K-co)*E(Q*z),
    (1-E(z))-A*(1-1/z),
    (1-O(z))-(1-theta/K)-A*(1-1/z)/p,
    E(R)+(R-1)/(R*(Q*R-1)),O(R)+1/(p*R)]
cert=list(map(S.factor,cert))
assert cert==[0]*len(cert)
print("incidence normalization, sign-change identity, recurrences, parity denominators, endpoints:",cert)
a,e=S.symbols("a e")
print("same-parity strict score comparison numerator:",
      S.expand(a*(2*a+e+2)**2-(a+1)*(2*a+e)**2))
```
