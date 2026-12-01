```python
from itertools import product
from collections import Counter
from fractions import Fraction as F
import numpy as np
import sympy as sp
from scipy.sparse import csr_matrix, vstack
from scipy.optimize import linprog

V = [(1,s,*u) for s in (1,2) for u in product(range(3), repeat=3)] + [(0,0,1,0,0)]
normals = [v for v in product(range(3), repeat=5) if next((a for a in v if a),0)==1]
pin = [sum(1<<i for i,h in enumerate(normals) if sum(a*b for a,b in zip(h,v))%3==0) for v in V]
D = {(1<<len(normals))-1}
P = []
for r in range(6):
    P.append(sorted(sum(1<<i for i,h in enumerate(pin) if d&h==d) for d in D))
    D = {d&h for d in D for h in pin if d&h!=d}
n = len(V)
E = (1<<n)-1
assert P[5]==[E]
print("P flats by rank:", list(map(len,P)), flush=True)

# Every spanning four-closed set contains a rank-four flat plus an outside point.
# First try forcing all hyperplanes spanned by this point and a rank-three intersection.
planes = set(P[3])
underH = {h:[z for z in planes if z&h==z] for h in P[4]}
def close_spanning(z):
    while True:
        old = z
        for h, sub in underH.items():
            w = z&h
            if w!=h and not any(w&k==w for k in sub):
                z |= h
        if z==old:
            return z

spanclosed = {E}
seeds = direct = 0
for h in P[4]:
    neighbors = [k for k in P[4] if h&k in planes]
    for i in range(n):
        p = 1<<i
        if p&h:
            continue
        seeds += 1
        z = h|p
        for k in neighbors:
            if k&p:
                z |= k
        if z==E:
            direct += 1
        else:
            spanclosed.add(close_spanning(z))
todo = list(spanclosed-{E})
while todo:
    z = todo.pop()
    for i in range(n):
        if not (z>>i)&1:
            w = close_spanning(z|(1<<i))
            if w not in spanclosed:
                spanclosed.add(w)
                todo.append(w)
print("four-closure: seeds / full in first pass / spanning closed sets:",
      seeds, direct, len(spanclosed), flush=True)

line = [(0,0),(1,1),(1,2),(1,4),(2,7)]
ground = E|(7<<n)
layers = [[] for _ in range(5)]
blocks = []
meta = {}
for r, S in enumerate(P[:5]+[sorted(spanclosed)]):
    for p in S:
        for l,u in line:
            h = p|(u<<n)
            meta[h] = (r,l,p.bit_count(),(p>>(n-1))&1)
            if r+l<5:
                layers[r+l].append(h)
            elif h!=ground:
                blocks.append(h)
old = layers[4]
print("parent layers:", list(map(len,layers)), "hyperplanes by line rank:",
      sorted(Counter(meta[h][1] for h in old).items()))
print("candidate counts by ambient rank:", sorted(Counter(sum(meta[h][:2]) for h in blocks).items()), flush=True)

def inc(upper,lower):
    a,b = np.array(upper,dtype=np.uint64), np.array(lower,dtype=np.uint64)
    return vstack([csr_matrix((a[i:i+256,None]&b)==b,dtype=np.int8)
                   for i in range(0,len(a),256)], format="csr")
rel = {k:[inc(layers[k],layers[j]) for j in range(k)] for k in range(1,5)}
relB = [inc(blocks,layers[j]) for j in range(4)]
cover = inc(blocks,old)
end = {}
def under(mats):
    return np.hstack([np.ones((mats[0].shape[0],1),dtype=np.int64)] +
                     [mats[j]@end[j] for j in range(1,len(mats))])
for k in range(1,5):
    end[k] = under(rel[k])
newflags = under(relB)
low = np.concatenate(([1],*[end[k].sum(axis=0) for k in (1,2,3)]))
flags = np.concatenate((low,end[4].sum(axis=0)))
def mob(t,h):
    return (-1)**((h^t).bit_count()) if t&h==t else 0
W = np.array([[mob(t,15),sum(mob(t,h) for h in (14,13,11)),mob(t,10)] for t in range(16)])
A,B,C = map(int,flags@W)
delta = (newflags-cover@end[4])@W[8:]
s = F(-B,2*C)
G0 = A+B*s+C*s*s
print("parent gamma:", (A,B,C), "H* ascending:", (A,4*A+B,6*A+2*B+C,4*A+B,A))
print("R, s, G0(s):", F(B*B,4*A*C),s,G0)

# Independent augmented-polynomial recursion, Props. 4.6-4.7.
for x in (0,-1,1):
    aug = {0:np.array([1],dtype=np.int64)}
    def rec(k,mats):
        return sum((-1)**(k-j+1)*sum(x**i for i in range(k-j+1))*(m@aug[j])
                   for j,m in enumerate(mats))
    for k in range(1,5):
        aug[k] = rec(k,rel[k])
    hp = sum((-1)**(6-j)*sum(x**i for i in range(5-j))*int(aug[j].sum()) for j in range(5))
    ev = np.array([(1+x)**4,x*(1+x)**2,x*x])
    assert hp==np.array([A,B,C])@ev
    assert np.array_equal(rec(4,relB)-cover@aug[4],delta@ev)
print("independent recursion agrees for parent and all",len(blocks),"corrections",flush=True)

# Equitable row/column compression, verified on the labeled incidence matrix.
def colors(keys):
    ids = {v:i for i,v in enumerate(sorted(set(keys)))}
    return np.array([ids[k] for k in keys])
def counts(matrix,labels):
    return matrix@np.eye(int(labels.max())+1,dtype=np.int64)[labels]
row = colors([meta[h] for h in old])
col = colors([(meta[h],tuple(d)) for h,d in zip(blocks,delta)])
while True:
    J = counts(cover.T,col)
    K = counts(cover,row)
    nr = colors([(int(i),tuple(v)) for i,v in zip(row,J)])
    nc = colors([(int(i),tuple(v)) for i,v in zip(col,K)])
    if np.array_equal(nr,row) and np.array_equal(nc,col):
        break
    row,col = nr,nc
ri = [np.flatnonzero(row==i)[0] for i in range(1+max(row))]
cj = [np.flatnonzero(col==j)[0] for j in range(1+max(col))]
Q = J[ri]
L = K[cj]
m = np.bincount(col)
nr = np.bincount(row)
assert np.array_equal(Q[row],J) and np.array_equal(L[col],K)
assert np.array_equal(nr[:,None]*Q,(m[:,None]*L).T)
d = [tuple(map(int,v)) for v in delta[cj]]
dg = [a+b*s+c*s*s for a,b,c in d]
den = s.denominator**2
ci = [int(mj)*int(z*den) for mj,z in zip(m,dg)]
assert all((z*den).denominator==1 for z in dg)
scale = max(map(abs,ci))
cf = np.array([v/scale for v in ci])
res = linprog(-cf,A_ub=Q,b_ub=np.ones(len(Q)),bounds=(0,None),method="highs-ds")
assert res.success,res.message
xp = [F(float(z)).limit_denominator(10**6) for z in res.x]
ym = -res.ineqlin.marginals
active = np.flatnonzero(ym>1e-10)
tight = np.flatnonzero(np.abs(Q.T@ym-cf)<1e-9)
YY = [F(0)]*len(Q)
if len(active):
    equations = sp.Matrix(Q[np.ix_(active,tight)].T.tolist())
    sol,params = equations.gauss_jordan_solve(sp.Matrix([ci[j] for j in tight]))
    assert len(params)==0
    for i,v in zip(active,sol):
        YY[i] = F(int(v.p),int(v.q))
assert min(xp)>=0 and min(YY)>=0
assert all(sum(int(q)*v for q,v in zip(rr,xp))<=1 for rr in Q)
assert all(sum(int(q)*v for q,v in zip(rr,YY))>=w for rr,w in zip(Q.T,ci))
gain = sum(v*w for v,w in zip(xp,ci))/den
assert gain==sum(YY)/den
prices = [v/(den*int(k)) for v,k in zip(YY,nr)]
assert all(sum(int(k)*p for k,p in zip(kk,prices))>=v for kk,v in zip(L,dg))
print("block classes: j (P-rank,line-rank,P-size,contains-e3) multiplicity delta primal")
for j,i in enumerate(cj):
    print(j,meta[blocks[i]],int(m[j]),d[j],str(xp[j]))
print("flat classes: i (P-rank,line-rank,P-size,contains-e3) multiplicity per-flat-price {j:blocks through flat}")
for i,k in enumerate(ri):
    print(i,meta[old[k]],int(nr[i]),str(prices[i]),{j:int(q) for j,q in enumerate(Q[i]) if q})
print("single-block gain range:", min(dg),max(dg))
print("exact LP gain:",gain,"fraction of deficit recovered:",gain/(-G0))
print("certified fractional maximum G(s):",G0+gain)
```
