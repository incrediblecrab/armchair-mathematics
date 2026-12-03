```python
from itertools import combinations
import sympy as s

# Check that the *same* binary point/plane incidences justify the outer
# cone for every extension F_{2^k}, not just for the field sizes sampled.
q = s.symbols('q', integer=True, positive=True)
K = q*q + q + 1
ambient = set(range(1, 16))
def H(n):
    return {p for p in ambient if (p & n).bit_count() % 2 == 0}
M = [H(n) for n in (1, 2, 4)]
T, U, W = M[0]&M[2], M[0]&M[1], M[1]&M[2]
o, = set.intersection(*M)
E = ambient - (T - {o})
def norm(row):
    return tuple(s.expand(x) for x in row)

def pencil(p, h):
    # Binary subspace containment is unchanged by scalar extension.
    # In a plane there are q+1 lines through p, in space K. Only T is lost.
    plane = H(h) if h else ambient
    lost = int(p == o and T <= plane)
    total = (q+1 if h else K) - lost
    incidences = sum(q+1 if J <= plane else 1 for J in M if p in J) - 2*lost
    two = sum(p in B and B <= plane for B in (U,W))
    one = incidences - 2*two
    return norm((total-one-two,one,two))

targets = {
    'marked': [(0,q+1,0),(0,q-1,2)],
    'unmarked': [(q+1,0,0),(q-2,3,0),(q,0,1),(q-1,1,1)],
    'space': [(K,0,0),(q*q,q+1,0),(q*q-q,2*q,1),((q-1)**2,3*q-3,2)],
}
for typ, rows in targets.items():
    choices = ([1,2,4] if typ=='marked' else
               sorted(ambient-{1,2,4}) if typ=='unmarked' else [0])
    for row in rows:
        witness = next((p,h) for h in choices for p in sorted(E)
                       if (not h or p in H(h)) and pencil(p,h)==norm(row))
        print(typ, norm(row), "binary witness (point, plane normal; 0=space)", witness)
for j in range(3):
    i,k = next((i,k) for i,k in combinations(sorted(E),2)
               if sum(i in J and k in J for J in M)==j)
    print("line type",j,"binary spanning points",(i,k))

# Independent Euler-polynomial check from (1.3). Adding m times the
# exceptional divisor one layer at a time gives O(-m) on P^2 at a point.
# At a line the normal bundle after q+1 point blowups is O(-q)^2,
# giving O(-s-mq,-m) on P^1 x P^1, where s is the prior degree of D.
m,a,u,v,b,t,S = s.symbols('m a u v b t S', integer=True)
C2=lambda x:x*(x-1)/2
C3=lambda x:x*(x-1)*(x-2)/6
point=s.factor(s.summation((1-m)*(2-m)/2,(m,1,u)))
line=s.factor(s.summation((1-S-m*q)*(1-m),(m,1,b)))
assert s.expand(point-C3(u))==0
assert s.expand(line-(S-1)*C2(b)-2*q*C3(b+1))==0
print("Euler corrections before inverse-Euler sign:",point,line)
bs=s.symbols('b0:3')
N=(q+1)*(q*q+1)
n=((q*q+1)*K-3*K+3,3*K-6,2)
ss=[a-j*u-(q+1-j)*v for j in range(3)]
P=C3(t*a-1)-3*C3(t*u)-(N-3)*C3(t*v)-sum(
    n[j]*line.subs({b:t*bs[j],S:t*ss[j]}) for j in range(3))
V=a**3-3*u**3-(N-3)*v**3-sum(nj*(3*sj*bj**2+2*q*bj**3)
                                 for nj,sj,bj in zip(n,ss,bs))
Q=-6*a**2+3*(3*u**2+(N-3)*v**2)+3*sum(nj*(sj*bj+bj**2)
                                         for nj,sj,bj in zip(n,ss,bs))
L=11*a-2*(3*u+(N-3)*v)+(2*q-3)*sum(nj*bj for nj,bj in zip(n,bs))
residual=s.Poly(6*P-(V*t**3+Q*t**2+L*t-6),t).as_expr().expand()
print("six times signed inverse-Euler minus cubic used in ray certificate:",residual)
assert residual==0
```
