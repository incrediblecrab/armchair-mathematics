```python
from sympy import QQ, Matrix, eye, zeros, symbols, Poly, cyclotomic_poly
from sympy.polys.fields import field
from collections import Counter

# Independent rational generators, not monomials of T-data. Two copies of
# 0--1 (indices 0,1 and 2,3), with Gamma straight and Delta crossed.
A = Matrix([[0, 2], [1, 0]])
G = Matrix.diag(A, A)
D = zeros(2).row_join(A).col_join(A.row_join(zeros(2)))
F, a, b, c, d = field("a,b,c,d", QQ)
seed = (a,b,c,d)
y = list(seed)
returns = []
for sweep in range(1,9):
    for K,J in [((0,2),(1,3)), ((1,3),(0,2))]:
        for j in J:
            for k in K:
                y[j] *= (1+y[k])**int(G[k,j]) * (y[k]/(1+y[k]))**int(D[k,j])
        for k in K:
            y[k] = 1/y[k]
    if tuple(y) == seed:
        returns.append(sweep)
assert 8 in returns
print("valued B2 twist: unrestricted rational Y returns", returns, flush=True)

# Compare every pre-mutation log Y with the actual tropical T difference on
# both colors, then use reference Y data outside the T-image on the same pair.
def trial(t, logy):
    t = None if t is None else list(t)
    logy = list(logy)
    reds, gaps = [], []
    for _ in range(8):
        for K,J in [((0,2),(1,3)), ((1,3),(0,2))]:
            if t is not None:
                for k in K:
                    g = sum(G[j,k]*t[j] for j in J)
                    b = sum(D[j,k]*t[j] for j in J)
                    assert g-b == logy[k]
                    t[k] = max(g,b)-t[k]
            gaps.extend(logy[k] for k in K)
            reds.append(sum(1 for k in K if logy[k]>0))
            for j in J:
                logy[j] += sum(G[k,j]*max(logy[k],0)+D[k,j]*min(logy[k],0) for k in K)
            for k in K:
                logy[k] = -logy[k]
    return t, logy, reds, gaps

t0 = [2,3,7,11]
B = (G-D)*Matrix.diag(1,-1,1,-1)
y0 = list(B.T*Matrix(t0))
t,y,r,g = trial(t0,y0)
assert t==t0 and y==y0 and min(map(abs,g))>0
print("T-lifted",t0,"initial log Y",y0,"batch reds",r,"min gap",min(map(abs,g)),flush=True)

# Pre-log Y = -v on the first batch and +v on the preceding batch,
# hence log Y = -v on all seed coordinates. Keep sqrt(2) exact.
from sympy import sqrt, simplify
v = [1,sqrt(2),1,sqrt(2)]
words = []
phase = [-1,-1-sqrt(2),-1-sqrt(2),-1,1,1+sqrt(2),1+sqrt(2),1]
for shift in range(8):
    y0 = [x*(phase[shift] if k%2==0 else -phase[(shift-1)%8]) for k,x in enumerate(v)]
    _,y,r,g = trial(None,y0)
    assert all(simplify(x-z)==0 for x,z in zip(y,y0)) and all(z!=0 for z in g)
    assert sum(r)==16
    words.append(''.join('+' if count==2 else '-' if count==0 else '?' for count in r[:8]))
print("nonliftable reference shifts (T-image requires y0+y2=y1+y3=0 in logs):",words,flush=True)

# Audit the general transfer-matrix argument for all finite Dynkin families.
# U_{h-1}(A/2)=0 and U_h(A/2)^2=I force M_A^h=diag(U_h,U_h).
def dyn(n,edges):
    A=zeros(n)
    for i,j,p,q in edges:
        A[i,j],A[j,i]=p,q
    return A

def chain(n):
    return [(i,i+1,1,1) for i in range(n-1)]

cases=[]
for n in range(1,13):
    cases.append(('A',n+1,dyn(n,chain(n))))
    if n>=2:
        A=dyn(n,chain(n)[:-1]+[(n-2,n-1,2,1)])
        cases.extend([('B',2*n,A),('C',2*n,A.T)])
    if n>=4:
        cases.append(('D',2*n-2,dyn(n,chain(n-1)+[(n-3,n-1,1,1)])))
for n,h in [(6,12),(7,18),(8,30)]:
    cases.append(('E',h,dyn(n,chain(n-1)+[(2,n-1,1,1)])))
cases.extend([('F',12,dyn(4,[(0,1,1,1),(1,2,2,1),(2,3,1,1)])),
              ('G',6,Matrix([[0,3],[1,0]]))])
for name,h,A in cases:
    n=A.rows
    prev,cur=zeros(n),eye(n)
    for _ in range(h):
        prev,cur=cur,A.T*cur-prev
    assert prev==zeros(n) and cur*cur==eye(n)
print("exact transfer identities:",dict(Counter(name for name,_,_ in cases)),
      "Coxeter numbers",sorted({h for _,h,_ in cases}))
```
