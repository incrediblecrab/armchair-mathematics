```python
import itertools as it
import math
import sympy as S
from collections import defaultdict

def mons(d):
    return [(i,j,d-i-j) for i in range(d+1) for j in range(d+1-i)]
def inc(a,i):
    return tuple(n+int(t==i) for t,n in enumerate(a))
def wt(a):
    return math.factorial(sum(a))//math.prod(math.factorial(i) for i in a)
def parity(i,a):
    return tuple(n%2 for n in inc(a,i))
def rot(p):
    i,a=p
    return (i+1)%3,(a[2],a[0],a[1])
def unpack(rows):
    n=len(rows)
    assert all(len(row)==j+1 for j,row in enumerate(rows))
    return S.Matrix(n,n,lambda i,j:S.Rational(rows[max(i,j)][min(i,j)],6))

A=unpack([[6],[0,18],[0,0,54],[-7,0,1,18],[9,-13,-23,0,54],[-2,1,-5,0,0,6],
          [-5,1,-23,-13,-23,9,54],[-2,-7,9,1,-5,-2,0,6],[1,0,-13,0,1,-7,0,0,18]])
B=unpack([[18],[0,6],[0,0,18],[0,0,0,36],[0,0,0,0,6],[-15,-1,-3,-8,0,54],
          [12,-5,0,-13,0,0,18],[0,0,0,0,-6,0,0,6],[0,0,-18,0,0,-5,-1,0,24],
          [-15,0,8,-3,1,-13,-13,-1,0,36],[0,0,-5,-12,-1,-9,2,1,0,0,24]])

x=S.symbols("x:3")
D=mons(4); idx={a:j for j,a in enumerate(D)}
def basis(p):
    return [(i,a) for i in range(3) for a in D if a[i]+a[(i+1)%3] and parity(i,a)==p]
z0=basis((1,1,1)); z1=basis((1,0,0))
rows=[(z0,A)]
for _ in range(3):
    rows.append((z1,B))
    z1=list(map(rot,z1))

Q=S.Matrix(3,3,lambda i,j:x[i]**2+x[(i-1)%3]**2 if i==j else -x[i]*x[j])
def lift(Y):
    T=S.zeros(len(D))
    for g in mons(3):
        for i,j in it.product(range(3),repeat=2):
            T[idx[inc(g,i)],idx[inc(g,j)]]+=wt(g)*Y[i,j]
    return T
assert lift(S.eye(3))==S.diag(*map(wt,D))

recovered=S.zeros(len(D))
crossrows=0
for Z,M in rows:
    J=list(M.rref()[1]); H=M.extract(J,J); C=M[J,:]
    delta=[H[:j,:j].det() for j in range(1,len(J)+1)]
    assert all(v>0 for v in delta)
    assert C.T*H.inv()*C==M
    E=S.zeros(len(Z),len(D))
    for k,(i,a) in enumerate(Z):
        E[k,idx[a]]=x[i]
    V=C*E
    recovered+=V.T*H.inv()*V
    crossrows+=len(J)
    print("block rank",len(J),"last Sylvester minor",delta[-1])
assert (recovered-lift(Q)).applyfunc(S.expand)==S.zeros(15)
y=S.symbols("y:3")
zy=S.Matrix([math.prod(y[i]**a[i] for i in range(3)) for a in D])
Y=S.Matrix(3,3,lambda i,j:S.Symbol("Y%d%d"%(min(i,j),max(i,j))))
assert S.expand((zy.T*lift(Y)*zy)[0]-sum(t*t for t in y)**3*(S.Matrix(y).T*Y*S.Matrix(y))[0])==0
print("exact congruence identity, unital metric and rank-one order reflection verified")
print("pencil size",crossrows+len(D),"=",crossrows,"+",len(D))
```
