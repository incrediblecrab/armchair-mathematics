```python
from math import comb
from itertools import combinations_with_replacement, combinations, product
from functools import cache
from collections import Counter
import numpy as np

U = (1,5,15,30,45,51,45,30,15,5,1)
shown = (1,5,15,25,30,26,16,7,0,0,0)

@cache
def mac(i,n):
    if i == 0:
        return 5 if n else 0
    s = 0
    for k in range(i,0,-1):
        if not n:
            break
        t = k
        while comb(t+1,k) <= n:
            t += 1
        n -= comb(t,k)
        s += comb(t+1,k+1)
    return s

def grow(i,n):
    return mac(i,n) - int(i >= 2 and n > 0)

def paired(i,x,y):
    return y <= grow(i,x) and U[i]-x <= grow(9-i,U[i+1]-y)

edge = {(i,x): tuple(y for y in range(U[i+1]+1) if paired(i,x,y))
        for i in range(10) for x in range(U[i]+1)}

# Lex standard monomials are the lex-smallest h[d]. The new generators
# occupy positions h[d]:mac(d-1,h[d-1]); use Eliahou-Kervaire on this slice.
pref = {}
up = {}
for d in range(1,12):
    mx = [m[-1] for m in reversed(list(combinations_with_replacement(range(5),d)))]
    for i in range(1,6):
        pref[d,i] = np.array([0]+[comb(v,i-1) for v in mx],dtype=np.int32).cumsum()
    up[d] = np.array([mac(d-1,n) for n in range(1+U[d-1])],dtype=np.int32)

def lexcol(H,j):
    col = []
    for i in range(1,6):
        d = j-i+1
        if not 1 <= d <= 11:
            col.append(0)
        else:
            lo = H[:,d] if d <= 10 else 0
            P = pref[d,i]
            col.append(P[up[d][H[:,d-1]]] - P[lo])
    return col

# At shift j=3m, q=rank Tor_{5-m}(A)->Tor_{5-m}(C).
# In rows 1..5, B minus reversed C has corrections +binom(5,m)-q
# in row m and -q in row m+1. The endpoint q_0=1 cancels the cone unit.
def column_ok(LB,LC,j,q):
    z = [0]*5
    if j%3 == 0:
        m = j//3
        if 1 <= m <= 5:
            z[m-1] += comb(5,m)-q
        if 0 <= m < 5:
            z[m] -= q
    c = 7 if j == 3 else 0
    b = 12 if j == 3 else 0
    tc, tb = LC[0]-c, LB[0]-b
    ok = (b-c == z[0]) & (tc >= 0) & (tb >= 0)
    for k in range(1,5):
        ac, ab = LC[k]-tc, LB[k]-tb
        if k == 4:
            return ok & (ac >= 0) & (ab >= 0) & (ab-ac == z[k])
        # Maximize the surviving entries in this row. This minimizes both
        # outgoing cancellations, leaving the most room in the next row.
        c = np.minimum(ac,ab-z[k])
        b = c+z[k]
        ok = ok & (c >= 0) & (b >= 0)
        tc, tb = ac-c, ab-b

# The image of exterior Koszul Tor is a quotient exterior algebra.
# Its initial ideal gives a simplicial complex with face numbers q_i.
# For v vertices and e edges the colex graph maximizes triangles.
ranks = []
for v in range(6):
    edges = sorted(combinations(range(v),2),key=lambda p:p[::-1])
    for e in range(len(edges)+1):
        G = set(edges[:e])
        tris = sum(all(t in G for t in combinations(s,2)) for s in combinations(range(v),3))
        ranks.extend((v,e,f) for f in range(tris+1))

def feasible(H):
    B = np.array(U,dtype=np.int32)-H[:,::-1]
    ok = np.ones(len(H),dtype=bool)
    masks = {}
    for j in range(1,16):
        lb, lc = lexcol(B,j), lexcol(H,15-j)[::-1]
        if j in (6,9,12):
            i = 5-j//3
            masks[i] = [column_ok(lb,lc,j,q) for q in range(comb(5,i)+1)]
        else:
            ok &= column_ok(lb,lc,j,int(j == 15))
    compatible = np.zeros(len(H),dtype=bool)
    for v,e,f in ranks:
        # Any independent subset of the CI pencil is regular. At most
        # ht((I_C)_2) <= 15-h_C(2) independent F's can die in Tor_1.
        compatible |= (masks[1][v] & masks[2][e] & masks[3][f]
                       & (v >= H[:,2]-10))
    return ok & compatible

# Positive control: an actual link in the coordinate-cube CI.
box = sorted(product(range(3),repeat=5),reverse=True)
E = [m for m in box if sum(m)==3][:7]
I = [m for m in box if any(all(a<=b for a,b in zip(g,m)) for g in E)]
hc = tuple(sum(sum(m)==10-i for m in I) for i in range(11))
assert feasible(np.array([hc],dtype=np.int32))[0], ("control failed",hc)
print("Actual monomial-link control:",hc,"length",sum(hc),flush=True)

# Enumerate each linked Hilbert function once, before intersecting with
# ANY cap. h_C(1)<5 is impossible: after killing a linear the four-variable
# cubic CI has degree-seven entry 4, whereas h_C(7)=7.
@cache
def mintail(i,x):
    if i == 7:
        return 0 if x == 7 else 1000
    return min((y+mintail(i+1,y) for y in edge[i,x]
                if i+1 != 6 or y >= 12),default=1000)

def rows(h,total):
    i,x = len(h)-1,h[-1]
    if total+mintail(i,x)>125:
        return
    if i == 7:
        yield h+(0,0,0)
        return
    for y in edge[i,x]:
        if i+1 != 6 or y >= 12:
            yield from rows(h+(y,),total+y)

shape = (31,46,52)
need = np.full(shape,99,dtype=np.int16)
visited = accepted = 0
by_p = Counter()
example = None
for q in edge[1,5]:
    group = list(rows((1,5,q),6+q))
    if not group:
        continue
    for start in range(0,len(group),16000):
        H = np.array(group[start:start+16000],dtype=np.int32)
        visited += len(H)
        F = H[feasible(H)]
        accepted += len(F)
        if not len(F):
            continue
        np.minimum.at(need,(F[:,3],F[:,4],F[:,5]),F[:,6])
        ps,ns = np.unique(F[:,6],return_counts=True)
        by_p.update(dict(zip(map(int,ps),map(int,ns))))
        X = F[(F <= np.array(shown)).all(axis=1)]
        if len(X):
            x = tuple(map(int,X[X.sum(axis=1).argmin()]))
            if example is None or sum(x)<sum(example):
                example = x
print("Linked profiles before/after Betti feasibility:",visited,accepted)
print("Passing profiles by p:",sorted(by_p.items()))
print("Shortest passing profile found under displayed cap:",example)

for k in range(3):
    need = np.minimum.accumulate(need,axis=k)
corners = []
for i,j,k in np.argwhere(need < 99):
    p = int(need[i,j,k])
    if ((i==0 or need[i-1,j,k]>p) and (j==0 or need[i,j-1,k]>p)
        and (k==0 or need[i,j,k-1]>p)):
        corners.append(tuple(map(int,(i,j,k,p))))
print("Minimal passing (a3,a4,a5,a6) corners:",len(corners),corners[:120])

def caps(h,total):
    i = len(h)-1
    if i == 6:
        y = 125-total
        if y >= 7 and y in edge[6,h[-1]] and 0 in edge[7,y]:
            yield h+(y,0,0,0)
        return
    for y in edge[i,h[-1]]:
        if total+y <= 118:
            yield from caps(h+(y,),total+y)

stat = Counter()
for a in caps((1,5,15),21):
    stat[a[7],"total"] += 1
    if a[6] >= 12:
        stat[a[7],"shadow"] += 1
    if need[a[3],a[4],a[5]] <= a[6]:
        stat[a[7],"Betti"] += 1
print("Pure strict-growth SUPERSET (not historical 1734): t,total,shadow,Betti")
for t in sorted({k[0] for k in stat}):
    print(t,*(stat[t,s] for s in ("total","shadow","Betti")))
```
