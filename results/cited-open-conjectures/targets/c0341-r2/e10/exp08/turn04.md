```python
from itertools import combinations, product
from collections import Counter
import numpy as np

K = [s for s in range(128) if s.bit_count() == 3]
N = {s: [t for t in K if not s&t] for s in K}
def sig(r):
    return tuple(sorted(sum(((a>>j)&1)<<i for i,a in enumerate(r)) for j in range(7)))
def walks(r):
    if len(r) == 8:
        if not r[0]&r[-1]: yield r
    else:
        for t in N[r[-1]]: yield from walks(r+(t,))
reps = {sig(r):r for r in walks((7,56))}
ss = sorted(reps)
idx = {s:i for i,s in enumerate(ss)}
ALL = (1<<len(ss))-1

# Value 6 means an omitted path, or ANY length >=6. Such lengths admit
# every endpoint pair. They cannot lie on an odd cycle shorter than 9:
# the rest of the cycle has length at least 2 in these simple skeletons.
def minimal(V):
    A=V.copy()
    for i in range(V.ndim):
        v,a=V.swapaxes(0,i),A.swapaxes(0,i)
        a[2:5] &= ~v[:3]
        a[5] &= ~(v[3]|v[4])
    return np.argwhere(A)+1
H=np.indices((6,)*8,dtype=np.int16)+1
V=np.ones((6,)*8,bool)
for i,j in combinations(range(8),2):
    l=H[i]+H[j]+min(j-i,8+i-j)
    V &= (l%2==0)|(l>=9)
hub=minimal(V)
print("extended hub valid/minimal/minimal with omissions:",int(V.sum()),len(hub),int((hub==6).any(axis=1).sum()))
del V,H
edges=[(0,1),(1,2),(2,3),(3,0),(4,0),(4,1),(4,2),(5,0),(5,2),(5,3),(4,5)]
adj=[[] for _ in range(6)]
for i,(a,b) in enumerate(edges):
    adj[a].append((b,i));adj[b].append((a,i))
C=set()
def cycles(a,b,seen,path):
    for c,e in adj[b]:
        if c==a and len(path)>=2:C.add(tuple(sorted(path+[e])))
        elif c>a and c not in seen:cycles(a,c,seen|{c},path+[e])
for a in range(6):cycles(a,a,{a},[])
H=np.indices((6,)*7,dtype=np.int16)+1
V=np.ones((6,)*7,bool)
for cyc in C:
    l=sum(2 if i<4 else H[i-4] for i in cyc)
    V &= (l%2==0)|(l>=9)
two=minimal(V)
print("extended two valid/minimal/minimal with omissions:",int(V.sum()),len(two),int((two==6).any(axis=1).sum()))
del V,H

def compat(a,b,l):
    j=3-(a&b).bit_count()
    return (7-2*j if l%2 else 2*j)<=l
def accepted(rows,tables):
    out=[]
    for r in rows:
        mask=tables[0][r[0]-1]
        for j in range(1,len(r)):
            mask &= tables[j][r[j]-1]
            if not mask:break
        out.append(bool(mask))
    return out
def table(pairs):
    return [int.from_bytes(np.packbits([compat(a,b,l) for a,b in pairs],bitorder='little').tobytes(),'little') for l in range(1,7)]
P=list(product(K,repeat=2))
HT={s:table([(s,t) for t in K]) for s in K}
TT={(s,j):table([(s,t[j]) for t in P]) for s in K for j in range(2)}
XY=table(P)
HP=[0]*len(hub);TP=[0]*len(two)
for i,key in enumerate(ss):
    r=reps[key]
    h=accepted(hub,[HT[s] for s in r])
    t=accepted(two,[TT[r[2*v],u-4] for u,v in edges[4:-1]]+[XY])
    for out,bs in [(HP,h),(TP,t)]:
        for j,b in enumerate(bs):out[j] |= int(b)<<i
def turn(key,t):
    return tuple(sorted(((a>>t)|(a<<(8-t)))&255 for a in key))
rot=[idx[turn(s,2)] for s in ss]
def rotate_mask(x):
    return sum(1<<rot[j] for j in range(len(ss)) if x>>j&1)
def minima(rows):
    out=[]
    for m in sorted(set(rows),key=lambda x:(x.bit_count(),x)):
        if not any((p&m)==p for p in out):out.append(m)
    return out
def meet(rows):
    v=ALL
    for m in rows:v &= m
    return v
masks=HP+TP+list(map(rotate_mask,TP))
A=minima(masks)
print("extended mixed mask count/minima histogram:",len(set(masks)),sorted(Counter(m.bit_count() for m in A).items()))
for m in A:
    examples=[(lab,tuple(map(int,rows[ls.index(m)]))) for lab,ls,rows in
              [("H",HP,hub),("T",TP,two),("Trot",list(map(rotate_mask,TP)),two)] if m in ls]
    print("minimum",hex(m),examples)
O=[15^(1<<i) for i in range(4)]
r=tuple(z for a in O for z in (a,112))
obit=1<<idx[sig(r)]
for label,rows in [("hub",HP),("all mixed",masks)]:
    groups=[meet(m for m in rows if bool(m&obit)==b) for b in (True,False)]
    print(label,"omit-one groups, bitcounts and exact masks:",[(g.bit_count(),hex(g)) for g in groups])
    for g in groups:
        for perm in [tuple((i+2)%8 for i in range(8)),tuple((-i)%8 for i in range(8))]:
            f=[idx[sig(tuple(reps[s][j] for j in perm))] for s in ss]
            assert g==sum(1<<f[i] for i in range(len(ss)) if g>>i&1)
print("number of signatures and canonical omit-one index:",len(ss),idx[sig(r)])
```
