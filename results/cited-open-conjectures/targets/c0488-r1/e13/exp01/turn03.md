```python
from math import comb
from itertools import combinations, combinations_with_replacement
from functools import cache
from collections import Counter

U = (1,5,15,30,45,51,45,30,15,5,1)
shown = (1,5,15,25,30,26,16,7,0,0,0)
corner = (1,5,7,9,11,12,12,7,0,0,0)

@cache
def mac(i,n):
    if i == 0:
        return 5*bool(n)
    out = 0
    for k in range(i,0,-1):
        if not n:
            break
        t = k
        while comb(t+1,k) <= n:
            t += 1
        n -= comb(t,k)
        out += comb(t+1,k+1)
    return out

def grow(i,n):
    return mac(i,n) - int(i>=2 and n>0)

edge = {(i,x): tuple(y for y in range(U[i+1]+1)
                     if y <= grow(i,x) and U[i]-x <= grow(9-i,U[i+1]-y))
        for i in range(10) for x in range(U[i]+1)}

def caps(h,total):
    i = len(h)-1
    if i == 6:
        t = 125-total
        if t>=7 and t in edge[6,h[-1]] and 0 in edge[7,t]:
            yield h+(t,0,0,0)
        return
    for y in edge[i,h[-1]]:
        if total+y <= 118:
            yield from caps(h+(y,),total+y)

exceptional = [a for a in caps((1,5,15),21)
               if a[6]>=12 and any(x<y for x,y in zip(a,corner))]
print("All shadow-eligible strict-growth caps failing corner dominance:")
for a in exceptional:
    print(a)

P = {}
for d in range(1,12):
    mx = [m[-1] for m in reversed(list(combinations_with_replacement(range(5),d)))]
    for i in range(1,6):
        accum = [0]
        for k in mx:
            accum.append(accum[-1]+comb(k,i-1))
        P[d,i] = accum

def lex_table(h):
    rows = [[0]*16 for _ in range(6)]
    rows[0][0] = 1
    for d in range(1,12):
        lo = h[d] if d<=10 else 0
        hi = mac(d-1,h[d-1])
        assert lo<=hi
        for i in range(1,6):
            rows[i][d+i-1] = P[d,i][hi]-P[d,i][lo]
    return rows

@cache
def solve_col(L,M,j,q):
    # L is the B lex column; M is the reflected C lex column, both rows 1..5.
    # x_i and y_i count cancellations across the i|i+1 boundaries.
    # Their differences are FIXED by linkage. Away from the prescribed outer
    # row choose their componentwise least nonnegative representatives.
    m,r = divmod(j,3)
    z = [0]*5
    if not r:
        if 1<=m<=5:
            z[m-1] += comb(5,m)-q
        if 0<=m<5:
            z[m] -= q
    x,y = [0],[0]
    D = 0
    for i in range(5):
        D = L[i]-M[i]-z[i]-D
        if i==0:
            s,t = L[i]-12*(j==3),M[i]-7*(j==3)
        elif i==4:
            s,t = 0,0
        else:
            s,t = max(0,D),max(0,-D)
        if s-t!=D or min(s,t)<0 or x[-1]+s>L[i] or y[-1]+t>M[i]:
            return None
        x.append(s)
        y.append(t)
    return (tuple(L[i]-x[i]-x[i+1] for i in range(5)),
            tuple(M[i]-y[i]-y[i+1] for i in range(5)))

ranks = []
for v in range(6):
    edges = sorted(combinations(range(v),2),key=lambda p:p[::-1])
    for e in range(len(edges)+1):
        G = set(edges[:e])
        mt = sum(all(p in G for p in combinations(t,2)) for t in combinations(range(v),3))
        ranks.extend((1,v,e,f,0,0) for f in range(mt+1))

def solve(h,certificate=False):
    hb = tuple(u-y for u,y in zip(U,reversed(h)))
    LB,LC = lex_table(hb),lex_table(h)
    L = list(zip(*LB[1:]))
    M = list(zip(*LC[:0:-1]))[::-1]
    cols = {}
    for j in (1,2,3,4,5,7,8,10,11,13,14,15):
        cols[j] = solve_col(L[j],M[j],j,int(j==15))
        if cols[j] is None:
            return None
    vals = {i:{q:col for q in range(comb(5,i)+1)
               if (col:=solve_col(L[15-3*i],M[15-3*i],15-3*i,q)) is not None}
            for i in (1,2,3)}
    for Q in ranks:
        if Q[1]<h[2]-10 or any(Q[i] not in vals[i] for i in (1,2,3)):
            continue
        if not certificate:
            return True
        cols.update({15-3*i: vals[i][Q[i]] for i in (1,2,3)})
        B = {(0,0):1}
        C = {(0,0):1}
        for j,(b,c) in cols.items():
            B.update({(i,j):n for i,n in enumerate(b,1) if n})
            C.update({(6-i,15-j):n for i,n in enumerate(c,1) if n})
        for T,H in ((B,hb),(C,h)):
            for j in range(16):
                assert sum((-1)**i*T.get((i,j),0) for i in range(6)) == sum(
                    (-1)**i*comb(5,i)*H[j-i] for i in range(6) if 0<=j-i<=10)
        return Q,B,C
    return None

for label,h in (("corner",corner),("displayed cap itself",shown)):
    res = solve(h,True)
    print(label,"hC",h,"length",sum(h),"hB",tuple(u-y for u,y in zip(U,reversed(h))))
    print("ranks and tables:",res,flush=True)

def subrows(h):
    i = len(h)-1
    if i==7:
        yield h+(0,0,0)
        return
    for y in edge[i,h[-1]]:
        if y<=shown[i+1] and (i+1!=6 or y>=12) and (i+1!=7 or y==7):
            yield from subrows(h+(y,))

passing = Counter()
total = 0
longest = None
for h in subrows((1,5)):
    total += 1
    if solve(h):
        passing[h[6],h[2]] += 1
        if longest is None or sum(h)>sum(longest):
            longest = h
print("Displayed cap: enumerated, passing",total,sum(passing.values()))
print("Passing by shadow",[(p,sum(v for (s,k),v in passing.items() if s==p))
                           for p in sorted({p for p,k in passing})])
print("Passing with no residual quadrics",sum(v for (s,k),v in passing.items() if k==15))
print("Longest passing profile",longest,"length",sum(longest) if longest else None)
```
