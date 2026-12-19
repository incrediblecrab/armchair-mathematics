```python
from math import comb
from itertools import combinations_with_replacement, combinations, product
from functools import cache
from collections import Counter
import numpy as np

def ci(*degrees):
    h = [1]
    for d in degrees:
        g = [0]*(len(h)+d-1)
        for i,x in enumerate(h):
            for j in range(d):
                g[i+j] += x
        h = g
    return tuple((h+[0]*11)[:11])

U = ci(3,3,3,3,3)
V = ci(2,3,3,3,3)
shown = (1,5,15,25,30,26,16,7,0,0,0)

# Check a necessary input condition for the comparison-map rank test:
# two coprime quadrics give C_7 <= CI(2,2,3,3,3)_7. Two independent
# noncoprime quadrics give L*l1,L*l2. The section by L uses <=4 variables
# and the colon by L uses <=3; both contain a regular sequence of cubics
# in the remaining variables. Thus C_7 <= CI(3^4)_7 + CI(3^3)_6.
print("Two-quadric upper bounds, coprime / shared factor:",
      ci(2,2,3,3,3)[7],ci(3,3,3,3)[7]+ci(3,3,3)[6])
assert ci(2,2,3,3,3)[7] == ci(3,3,3,3)[7]+ci(3,3,3)[6] == 5 < 7

@cache
def mac(i,n):
    if i == 0:
        return 5*bool(n)
    v = 0
    for k in range(i,0,-1):
        if not n:
            break
        t = k
        while comb(t+1,k)<=n:
            t += 1
        n -= comb(t,k)
        v += comb(t+1,k+1)
    return v

def growth(i,n):
    return mac(i,n)-int(i>=2 and n>0)

edge = {(i,x):tuple(y for y in range(U[i+1]+1)
                    if y<=growth(i,x) and U[i]-x<=growth(9-i,U[i+1]-y))
        for i in range(10) for x in range(U[i]+1)}

def profiles(h,budget,bound):
    i = len(h)-1
    if i==7:
        yield h+(0,0,0)
        return
    for y in edge[i,h[-1]]:
        if (y<=bound[i+1] and y<=budget and (i+1!=6 or y>=12)
                and (i+1!=7 or y==7)):
            yield from profiles(h+(y,),budget-y,bound)

def caps(h,total):
    i = len(h)-1
    if i==6:
        t = 125-total
        if t>=7 and t in edge[6,h[-1]] and 0 in edge[7,t]:
            yield h+(t,0,0,0)
        return
    for y in edge[i,h[-1]]:
        if total+y<=118:
            yield from caps(h+(y,),total+y)

P,up = {},{}
for d in range(1,12):
    mx = [s[-1] for s in reversed(list(combinations_with_replacement(range(5),d)))]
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
    # At each boundary x-y is fixed by the mapping cone. Use the smallest
    # nonnegative cancellation counts x,y with that difference, except
    # where the first (B generators / C socle) row prescribes both.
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

allcaps = np.array(list(caps((1,5,15),21)))
assert len(allcaps)==11185
assert feasible(np.array([shown]))[0]
box = list(product(range(3),repeat=5))
E = sorted((m for m in box if sum(m)==3),reverse=True)[:7]
I = [m for m in box if any(all(a<=b for a,b in zip(g,m)) for g in E)]
control = tuple(sum(sum(m)==10-i for m in I) for i in range(11))
assert feasible(np.array([control]))[0] and sum(control)==131 and control[2]==14

accepted = []
for c2,bound in ((14,V),(15,U)):
    H = np.array(list(profiles((1,5,c2),125-6-c2,bound)))
    F = np.concatenate([X[feasible(X)] for X in np.array_split(H,1+len(H)//12000)])
    accepted.append(F)
    X = F[(F<=np.array(shown)).all(axis=1)]
    print("C2, enumerated, Betti-pass, under displayed cap, p counts there:",
          c2,len(H),len(F),len(X),sorted(Counter(map(int,X[:,6])).items()),flush=True)

for label,F in (("at most one quadric",np.concatenate(accepted)),("no quadrics",accepted[1])):
    a = np.full((31,46,52),99,dtype=np.int16)
    np.minimum.at(a,(F[:,3],F[:,4],F[:,5]),F[:,6])
    for k in range(3):
        a = np.minimum.accumulate(a,axis=k)
    corners = []
    for i,j,k in np.argwhere(a<99):
        p = a[i,j,k]
        if ((i==0 or a[i-1,j,k]>p) and (j==0 or a[i,j-1,k]>p)
                and (k==0 or a[i,j,k-1]>p)):
            corners.append(tuple(map(int,(i,j,k,p))))
    passed = allcaps[a[allcaps[:,3],allcaps[:,4],allcaps[:,5]]<=allcaps[:,6]]
    print(label,"minimal (a3,a4,a5,a6) corners:",corners)
    print("passing caps in full superset:",len(passed),"by t:",
          sorted(Counter(map(int,passed[:,7])).items()))
    for i,j,k,p in corners[:10]:
        ix = (F[:,3]==i)&(F[:,4]==j)&(F[:,5]==k)&(F[:,6]==p)
        print("  corner witness",tuple(map(int,F[ix][0])))

omega = sorted((x for x in product(range(4),repeat=6)
                if sum(x)==3 and 3 not in x[1:5]),reverse=True)[7]
print("omega'_8, H'_8:",omega,sum(omega[i]*3**(4-i) for i in range(5)))
```
