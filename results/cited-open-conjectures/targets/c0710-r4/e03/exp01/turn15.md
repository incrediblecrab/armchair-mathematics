```python
from itertools import combinations
from math import gcd, isqrt
from fractions import Fraction
from collections import Counter
import sympy as sp

# A small, independently reconstructible Chabauty certificate.
S = (0,1,4,14,17,32)
p = 11
x,t = sp.symbols("x t")
F = sp.prod(x+s for s in S)
Ft = sp.Poly(sp.prod(1+s*t for s in S),t)
U = [sp.Integer(1)]
for k in range(1,11):
    U.append((Ft.nth(k)-sum(U[j]*U[k-j] for j in range(1,k)))/2)
b0,b1 = sp.Matrix([[U[k+3],U[k+4]] for k in (1,2)]).inv()*sp.Matrix([-U[k+5] for k in (1,2)])
B = b0+b1*x+x*x
A = sum(b*U[k]*x**(j+3-k) for j,b in enumerate((b0,b1,1)) for k in range(j+4))
R = sp.Poly(A*A-B*B*F,x)
assert R.degree()==2
# t^2*R(1/t) divided by its t^2 coefficient: the exact monic residual quadratic.
a,b = [Fraction(R.nth(j)/R.nth(0)) for j in (1,2)]
def mod(v,m):
    return v.numerator*pow(v.denominator,-1,m)%m
assert mod(a,p)==mod(b,p)==0
aa,bb = mod(a/p,p),mod(b/p,p)
v0,v1 = bb,(aa-sum(S)*pow(2,-1,p)*bb)%p
zero = v1*pow(v0,-1,p)%p
squares = {j*j%p for j in range(p)}
disks = [(j,y) for j in range(p) for y in range(p) if (y*y-int(F.subs(x,j)))%p==0]
assert len(disks)==6 and all(not y for _,y in disks) and zero not in {j for j,y in disks}
print("S",S,"B(x)",B,"A(x)",A)
print("exact residual t^2+a*t+b:",a,b,"(a/11,b/11) mod 11",(aa,bb),
      "log/11",(v0,v1),"annihilator zero",zero,"affine F11 disks",disks,flush=True)

# Reuse precisely the 387 rank-one forbidden shapes in the first open
# window. Test whether the resulting necessary conditions alone settle N=53.
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
from pysat.formula import IDPool

H = (0,1,4,10,11,14,17,28,32,43,47,51,52)
low = int("d020b092685408064c540140c0c10140000103601220a0944404a042942019402504101a20e008010400a090340b00c1100b0081c06107021006a02802c0800a01770a0410420848808400020100005c80e1054946104011740a04a00008182020a08880c026000c3910030002288310e406620408c110f0822002412400480c0205014000901266110a0009205c88d000022115c00600a590652207102083104011140242b08088c015303440510009108a08002a810402ac800001304402080000c40214280010f251803000074088a0c1bc341101",16)
N = 53
forbid = set()
for i,S in enumerate(combinations(H,6)):
    if not (low>>i&1):
        continue
    g = gcd(*(s-S[0] for s in S))
    T = tuple((s-S[0])//g for s in S)
    for K in (T,tuple(T[-1]-s for s in reversed(T))):
        for d in range(1,(N-1)//K[-1]+1):
            for j in range(N-d*K[-1]):
                forbid.add(tuple(j+d*k for k in K))
assert len(forbid)==5240
def cap(L):
    if L==4:
        return 3
    if L==5:
        return 4  # Conservative; follows from no four consecutive squares.
    return sum(isqrt(1+24*j)**2==1+24*j for j in range(L))
bounds = [(tuple(range(j,j+L*d,d)),cap(L))
          for L in range(4,53) for d in range(1,(N-1)//(L-1)+1)
          for j in range(N-(L-1)*d)]
pool = IDPool(start_from=N+1)
with Solver(name="glucose4") as sol:
    for K in forbid:
        sol.add_clause([-1-j for j in K])
    for K,c in bounds:
        L,d = len(K),K[1]-K[0]
        if L<52 and cap(L+1)==c and (K[0]>=d or K[-1]+d<N):
            continue
        sol.append_formula(CardEnc.atmost([j+1 for j in K],c,vpool=pool,encoding=EncType.seqcounter).clauses)
    sol.append_formula(CardEnc.equals(list(range(1,N+1)),13,vpool=pool,encoding=EncType.seqcounter).clauses)
    for j in (0,1,51,52):
        sol.add_clause([j+1])
    sol.conf_budget(30000)
    sat = sol.solve_limited()
    print("13-index pattern surviving all 5240 forbidden placements and finite-window bounds at N=53:",sat)
    if sat:
        P = {v-1 for v in sol.get_model() if 1<=v<=N}
        assert len(P)==13 and all(not P.issuperset(K) for K in forbid)
        assert all(len(P.intersection(K))<=c for K,c in bounds)
        print("surviving pattern only, NOT an arithmetic progression certificate:",sorted(P),
              "subwindow inequalities verified",len(bounds))
```
