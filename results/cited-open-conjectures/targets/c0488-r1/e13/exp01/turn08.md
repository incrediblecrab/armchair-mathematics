```python
from math import comb
from itertools import combinations, combinations_with_replacement
from functools import cache
from collections import Counter
import numpy as np

U = (1,5,15,30,45,51,45,30,15,5,1)
V = (1,5,14,26,35,35,26,14,5,1,0)
shown = (1,5,15,25,30,26,16,7,0,0,0)

@cache
def mac(i,n):
    if i == 0:
        return 5*bool(n)
    out = 0
    for k in range(i,0,-1):
        if not n:
            break
        t = k
        while comb(t+1,k)<=n:
            t += 1
        n -= comb(t,k)
        out += comb(t+1,k+1)
    return out

def grow(i,n):
    return mac(i,n) - int(i>=2 and n>0)

edge = {(i,x):tuple(y for y in range(U[i+1]+1) if
                    y<=grow(i,x) and U[i]-x<=grow(9-i,U[i+1]-y))
        for i in range(10) for x in range(U[i]+1)}

def caps(h,total):
    i = len(h)-1
    if i==6:
        y = 125-total
        if 7<=y<=11 and y in edge[6,h[-1]] and 0 in edge[7,y]:
            yield h+(y,0,0,0)
        return
    for y in edge[i,h[-1]]:
        if total+y<=118:
            yield from caps(h+(y,),total+y)

def profiles(h,budget,bound):
    i = len(h)-1
    if i==7:
        yield h+(0,0,0)
        return
    for y in edge[i,h[-1]]:
        if (y<=min(bound[i+1],budget) and (i+1!=6 or y>=12)
                and (i+1!=7 or y==7)):
            yield from profiles(h+(y,),budget-y,bound)

P,up = {},{}
for d in range(1,12):
    mx = [m[-1] for m in reversed(list(combinations_with_replacement(range(5),d)))]
    for i in range(1,6):
        P[d,i] = np.array([0]+[comb(v,i-1) for v in mx],dtype=np.int32).cumsum()
    up[d] = np.array([mac(d-1,n) for n in range(1+U[d-1])])

def lexcol(H,j):
    col = []
    for i in range(1,6):
        d = j-i+1
        if 1<=d<=11:
            lo = H[:,d] if d<=10 else 0
            col.append(P[d,i][up[d][H[:,d-1]]]-P[d,i][lo])
        else:
            col.append(0)
    return col

def colok(L,M,j,q):
    m,r = divmod(j,3)
    z = [0]*5
    if not r:
        if 1<=m<=5:
            z[m-1] += comb(5,m)-q
        if 0<=m<5:
            z[m] -= q
    a = b = D = 0
    ok = True
    for i in range(5):
        D = L[i]-M[i]-z[i]-D
        if i==0:
            x,y = L[i]-12*(j==3),M[i]-7*(j==3)
        elif i==4:
            x,y = 0,0
        else:
            x,y = np.maximum(0,D),np.maximum(0,-D)
        ok = ok & (x-y==D) & (x>=0) & (y>=0) & (a+x<=L[i]) & (b+y<=M[i])
        a,b = x,y
    return ok

ranks = []
for v in (4,5):
    edges = sorted(combinations(range(v),2),key=lambda p:p[::-1])
    for e in range(len(edges)+1):
        G = set(edges[:e])
        mt = sum(all(p in G for p in combinations(t,2)) for t in combinations(range(v),3))
        ranks.extend((v,e,f) for f in range(mt+1))

def feasible(H):
    B = np.array(U)-H[:,::-1]
    ok = np.ones(len(H),dtype=bool)
    masks = {}
    for j in range(1,16):
        L,M = lexcol(B,j),lexcol(H,15-j)[::-1]
        if j in (6,9,12):
            i = 5-j//3
            masks[i] = [colok(L,M,j,q) for q in range(comb(5,i)+1)]
        else:
            ok &= colok(L,M,j,int(j==15))
    compatible = np.zeros(len(H),dtype=bool)
    for v,e,f in ranks:
        compatible |= masks[1][v] & masks[2][e] & masks[3][f] & (v>=H[:,2]-10)
    return ok & compatible

A = np.array(list(caps((1,5,15),21)))
assert len(A)==9858
F = []
for c2,bound in ((14,V),(15,U)):
    H = np.array(list(profiles((1,5,c2),125-6-c2,bound)))
    F.extend(X[feasible(X)] for X in np.array_split(H,6))
F = np.concatenate(F)
assert len(F)==32203
Pmax = int(max(F[:,6]))
possible = []
print("p : minimal triples (a3,a4,a5) for that exact p ; number of wider caps")
for p in range(12,Pmax+1):
    X = F[F[:,6]==p]
    idx = np.zeros((31,46,52),dtype=bool)
    idx[X[:,3],X[:,4],X[:,5]] = True
    for k in range(3):
        idx = np.maximum.accumulate(idx,axis=k)
    corner = idx.copy()
    corner[1:] &= ~idx[:-1]
    corner[:,1:] &= ~idx[:,:-1]
    corner[:,:,1:] &= ~idx[:,:,:-1]
    cc = [tuple(map(int,x)) for x in np.argwhere(corner)]
    ok = idx[A[:,3],A[:,4],A[:,5]] & (A[:,6]>=p)
    print(p,cc,int(ok.sum()))
    possible.append(ok)
possible = np.array(possible)
anypass = possible.any(axis=0)
assert np.array_equal(anypass,(A[:,5]>=12)&(A[:,6]>=12))
assert np.array_equal(anypass,possible[0])
noninterval = []
for a,col in zip(A,possible.T):
    ps = np.flatnonzero(col)+12
    if len(ps) and not np.all(np.diff(ps)==1):
        noninterval.append((tuple(a),tuple(ps)))
print("All survivors admit p=12; noninterval shadow sets:",len(noninterval))
print("Historical-range WIDER pool, t : total / a6>=12 / Betti survivors")
for t in range(7,12):
    mask = A[:,7]==t
    print(t,int(mask.sum()),int((mask & (A[:,6]>=12)).sum()),int((mask&anypass).sum()))
print("Surviving displayed shadows:",
      (np.flatnonzero(possible[:,(A==np.array(shown)).all(axis=1)].ravel())+12).tolist())
print("Marginal-only guaranteed lower bound among historical pure caps:",
      1734-int((~anypass).sum()))
```
