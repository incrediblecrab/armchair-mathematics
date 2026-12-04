```python
from itertools import combinations, product
from functools import reduce
from math import gcd
from collections import Counter
import sympy as S

# Independent intersection certificate: enumerate affine circuits of all 18
# base vertices, including pairs of simplices on opposite sides of x=0.
V2 = [(1,0),(0,1),(-1,-1)]
A = [v+(0,0) for v in V2]
B = [(0,0)+v for v in V2]
V = [(x,*v) for x in (-1,0,1) for v in A+B]
idx = {v:i for i,v in enumerate(V)}
def mask(points):
    return sum(1<<idx[v] for v in set(points))
T = []
for s in (-1,1):
    T.append(mask([(0,*v) for v in A]+[(s,*v) for v in B]))
    for Z,Y,a in [(A,B,s),(B,A,0)]:
        for i in range(3):
            u,v = Z[i],Z[(i+1)%3]
            J = [(a,*y) for y in Y]
            T += [mask(J+[(0,*u),(0,*v),(s,*v)]),
                  mask(J+[(0,*u),(s,*u),(s,*v)])]
def det(rows):
    a = [list(row) for row in rows]
    n,sign,den = len(a),1,1
    for j in range(n-1):
        p = next((p for p in range(j,n) if a[p][j]),None)
        if p is None: return 0
        if p!=j:
            a[p],a[j] = a[j],a[p]
            sign = -sign
        for i in range(j+1,n):
            a[i][j+1:] = [(a[j][j]*a[i][k]-a[i][j]*a[j][k])//den
                           for k in range(j+1,n)]
        den = a[j][j]
    return sign*a[-1][-1]
rows = [(1,*v) for v in V]
D6 = {I:det([rows[i] for i in I]) for I in combinations(range(len(V)),6)}
circs = set()
for I in combinations(range(len(V)),7):
    cof = [(-1)**j*D6[I[:j]+I[j+1:]] for j in range(7)]
    if not any(cof): continue
    pos = sum(1<<i for i,z in zip(I,cof) if z>0)
    neg = sum(1<<i for i,z in zip(I,cof) if z<0)
    circs.add(tuple(sorted((pos,neg))))
bad = [(i,j) for i,j in combinations(range(len(T)),2)
       if any(((a&T[i])==a and (b&T[j])==b) or ((b&T[i])==b and (a&T[j])==a)
              for a,b in circs)]
assert not bad and len(set(T))==26
vols = [abs(D6[tuple(i for i in range(len(V)) if F>>i&1)]) for F in T]
assert all(v%3==0 for v in vols) and sum(vols)//3 == 5*2*3*3//3
def rot(z): return (-z[1],z[0]-z[1])
def gen(v): return (-v[0],*rot(v[1:3]),*rot(v[3:5]))
assert {mask(gen(v) for i,v in enumerate(V) if F>>i&1) for F in T}==set(T)
print("Circuits, simplex pairs, bad pairs, base volume histogram:",
      len(circs),len(T)*(len(T)-1)//2,len(bad),Counter(v//3 for v in vols))
print("k=2 join: facets and volume =",len(T)*6**4,sum(vols)//3*6**4)

# Direct fixed-point counts in the independent join grades, then multiplication
# by the characteristic determinants. No h* numerator from run 1 is used.
N = 9
grid = list(product(range(-N,N+1),repeat=2))
def gauge(z): return max(z[0]+z[1],-2*z[0]+z[1],z[0]-2*z[1])
def hexg(z): return max(abs(z[0]),abs(z[1]),abs(z[0]-z[1]))
def conv(a,b):
    return [sum(a[i]*b[m-i] for i in range(m+1)
                if i<len(a) and m-i<len(b)) for m in range(N+1)]
def power(a,k):
    return reduce(conv,[a]*k,[1])
def detco(M):
    return list(map(int,M.charpoly().all_coeffs()))
C = S.Matrix([[0,-1],[1,-1]])
D = S.diag(S.Matrix([[-1]]),C,C,S.eye(1))
R = S.Matrix([[1,-1],[1,0]])
J = S.zeros(2).row_join(S.eye(2)).col_join(R.row_join(S.zeros(2)))
orders = (1,2,3,4,6,12)
weights = (1,1,2,2,2,4)
def rotate(z,p):
    for _ in range(p%3): z=rot(z)
    return z
Bs,Ms = [],[]
for o in orders:
    p = 12//o
    fixed = [z for z in grid if rotate(z,p)==z and gauge(z)<=N]
    Lb = [(sum((-1)**p*x==x for x in range(-m,m+1)) *
           sum(gauge(z)+gauge(w)<=m and (sum(z)+sum(w)-m)%3==0
               for z,w in product(fixed,repeat=2))) for m in range(N+1)]
    if o==1:
        shell = Counter(hexg(z)+hexg(w) for z,w in product(grid,repeat=2))
    else:
        assert (J**p-S.eye(4)).det()!=0
        shell = {0:1}
    Bs.append((Lb,detco(D**p)))
    Ms.append(([shell.get(i,0) for i in range(N+1)],detco(J**p)))
def Ktrace(k):
    out=[]
    for (Lb,Db),(shell,Dj) in zip(Bs,Ms):
        sh = power(shell,k)
        Lr = [sum(sh[:m+1]) for m in range(N+1)]
        out.append(conv(conv(Lb,Lr),conv(Db,conv([1,-1],power(Dj,k)))))
    return out
for k,m in [(2,8),(4,3)]:
    H = Ktrace(k)
    h = [row[m] for row in H]
    Z = sum(a*b for a,b in zip(h,weights))
    print("Independent k,m,traces,block,sum,multiplicity:",
          k,m,h,h[2]+h[4]+2*h[5],Z,Z//12)
    assert Z%12==0

Hb = [conv(a,b) for a,b in Bs]
Hr = [conv([sum(sh[:m+1]) for m in range(N+1)],conv([1,-1],dj)) for sh,dj in Ms]
def invariant(H):
    nums = [sum(a*b for a,b in zip(col,weights)) for col in zip(*H)]
    assert all(n%12==0 for n in nums)
    return [n//12 for n in nums]
print("Base and single moving-pair invariant coefficients through degree 9:",
      invariant(Hb),invariant(Hr))
# The k-pair shell series is the kth power, as is det(I-tJ^p).
# Hence H(P_k) is a graded tensor product, so invariant supports add for ALL k.
```
