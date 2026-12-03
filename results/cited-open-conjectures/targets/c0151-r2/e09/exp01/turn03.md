```python
from fractions import Fraction as F
from itertools import combinations
import numpy as np
import sympy as s

# Balanced K_{k,k,k,k} minus one edge. The endpoints are singleton types 1 and 3.
part = np.array([0,0,1,1,2,3])
A = (part[:,None] != part).astype(np.int64)
A[1,3] = A[3,1] = 0
edges = list(zip(*np.where(np.triu(A,1))))
def form(w):
    w = np.array(w,dtype=np.int64)
    n = int(w.sum())
    H = np.zeros((4,4),dtype=np.int64)
    W = 0
    for a,b in edges:
        S = np.zeros((6,6,4),dtype=np.int64)
        t = 0
        for c in np.flatnonzero(A[a]&A[b]):
            t += int(w[c])
            adj = A[[a,b,c]]
            d = adj.sum(axis=0)
            known = np.where(d==3,3,adj.argmin(axis=0))
            seen = adj.argmax(axis=0)
            assert np.all(d>=1)
            for x in range(6):
                for y in range(6):
                    v = np.array([4*A[x,y],0,0,0])
                    if min(d[x],d[y])>=2:
                        v[0] += 4*int(known[x]==known[y])-1
                    elif max(d[x],d[y])==1:
                        assert seen[x]==seen[y]
                        v[3] = 1
                    else:
                        i,j = (x,y) if d[x]==1 else (y,x)
                        if known[j]==3: v[1:3] = [-1,-2]
                        else: v[1 if known[j]==seen[i] else 2] = 1
                    S[x,y] += w[c]*v
        ew = int(w[a]*w[b])
        W += ew*t*t
        S = S.reshape(36,4)
        xy = (w[:,None]*w[None,:]).ravel()
        H += ew*(S.T @ (xy[:,None]*S))
    H[0,0] -= 9*n*n*W
    return s.Matrix(H.tolist()), W

k,L = s.symbols('k L')
def bags(i):
    return [i-1,1,i-1,1,i,i]
tab = [form(bags(i)) for i in range(1,10)]
def poly(vals):
    # Degree <=6: each term counts six independent vertex draws.
    p = s.factor(s.interpolate(list(enumerate(vals[:7],1)),k))
    assert all(p.subs(k,i)==vals[i-1] for i in (8,9))
    return p
H = s.Matrix(4,4,lambda i,j:poly([h[i,j] for h,w in tab]))
W = poly([w for h,w in tab])
den = 16*(4*k)**2*W
print("unordered root weight W =",W,"H =",H.tolist(),flush=True)
assert H[1,3]==H[2,3]==0
M = H[1:3,1:3]
h = H[1:3,0]
minQ0 = s.factor(H[0,0]-(h.T*M.inv()*h)[0])
free = s.factor(minQ0-H[0,3]**2/H[3,3])
print("unnormalized lower bound for Q>=0 (if H03>=0):",minQ0)
print("unnormalized unrestricted-real lower bound:",free)
print("k : zero excess, relaxed Q>=0 lower bound, unrestricted lower bound")
for i in range(2,7):
    print(i,*[s.factor((p/den).subs(k,i)) for p in (H[0,0],minQ0,free)])
def shifted_sign(p,i):
    a,b = s.fraction(s.factor(p))
    aa,bb = (s.Poly(z.subs(k,k+i),k).all_coeffs() for z in (a,b))
    return (min(aa)>0 and min(bb)>0) or (max(aa)<0 and max(bb)<0)
for label,p in [('zero',H[0,0]),('Q>=0',minQ0),('free',free)]:
    for i in range(2,12):
        if all(shifted_sign(z,i) for z in (M[0,0],M.det(),H[3,3],H[0,3],W,p)):
            print(label,"positive for all k >=",i,"by shifted coefficient signs")
            break
    print(label,"limit k^2 times weighted excess/lower bound:",s.limit(k*k*p/den,k,s.oo))

quot = s.Matrix(A.tolist())*s.diag(*bags(k))
cp = s.factor(quot.charpoly(L).as_expr())
print("quotient charpoly for entire family:",cp)
for i in (2,3,4):
    p = s.Poly(cp.subs(k,i),L)
    lo=hi=F(0)
    for (u,v),m in p.intervals(eps=s.Rational(1,10**11)):
        u,v=F(u),F(v)
        assert v<=0 or u>=0
        if u>0:
            lo+=m*u*u
            hi+=m*v*v
    d0,d1=9*i*i-hi,9*i*i-lo
    print("actual k",i,"D bracket in millionths:",
          int(10**6*d0)//1, -((-10**6*d1)//1),flush=True)

# The turn-1 tripartite screen used the four-clique threshold in its D print.
# Recover the interval with the actual clique number for both 8-vertex witnesses.
for w in ([1,1,1,1,4,0],[1,1,1,1,1,3]):
    ix=np.flatnonzero(w)
    r=len(set(part[ix]))
    p=(s.Matrix(A[np.ix_(ix,ix)].tolist())*s.diag(*[int(w[i]) for i in ix])).charpoly(L).as_poly()
    lo=hi=F(0)
    for (u,v),m in p.intervals(eps=s.Rational(1,10**11)):
        u,v=F(u),F(v)
        assert v<=0 or u>=0
        if u>0: lo+=m*u*u; hi+=m*v*v
    T=F(sum(w)**2*(r-1)**2,r*r)
    print("n=8 actual r",r,"D bracket in millionths:",
          (10**6*(T-hi))//1,-((-10**6*(T-lo))//1))
```
