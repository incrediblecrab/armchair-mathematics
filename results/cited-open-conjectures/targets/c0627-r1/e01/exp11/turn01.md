```python
from itertools import product
from math import comb
import numpy as np

q = 4
H = 2*q - 1
Ds = [(a,b,c,d) for a,b,c,d in product(range(1,q), repeat=4)
      if (a+b)%q and (c+d)%q and (a*d-b*c)%2 and (a,c)<(b,d)]
# The omitted column swaps give exactly the same atom.
def transfer(D):
    a,b,c,d = D
    E = [[[] for t in range(q)] for s in range(q)]
    for x,y,e in product(range(q),range(q),range(2)):
        s = (-a*(x+e)-b*(y+e))%q
        t = (c*(x+e)+d*(y+e))%q
        E[s][t].append((x+y+e, comb(q-1,x)*comb(q-1,y)))
    assert all(len(entry)==2 for row in E for entry in row)
    return E

Es = [transfer(D) for D in Ds]
ranks = [5,9,11,13,15]
bits = H*max(ranks)+5
mask = (1<<bits)-1
Ms = [np.array([[sum(w << (bits*j) for j,w in cell) for cell in row]
                for row in E],dtype=object) for E in Es]
def last_trace(P,E,L):
    return sum(w*((int(P[t,s]) >> (bits*(L-j))) & mask)
               for s in range(q) for t in range(q) for j,w in E[s][t])
stats = {r:[] for r in ranks}
for ia,A in enumerate(Ms):
    for ib,B in enumerate(Ms):
        AB = A@B
        for r in ranks:
            P = np.linalg.matrix_power(AB,(r-1)//2)
            for ic,E in enumerate(Es):
                stats[r].append((last_trace(P,E,r*q),(ia,ib,ic)))
print("q=4 matrices, row-major, modulo column swap:",Ds)
for r,data in stats.items():
    print("AB^pattern=(AB)^m C", "r",r,"tested",len(data),
          "zero",sum(n==0 for n,_ in data),"min",min(data),"max",max(data))

# Independent indexed-subsequence DP for the minimum at rank five.
r=5
expected,(ia,ib,ic)=min(stats[r])
I=np.zeros((r*q+1,)+(q,)*r,dtype=np.int64)
I[(0,)+(0,)*r]=1
for i,k in enumerate([ia,ib,ia,ib,ic]):
    a,b,c,d=Ds[k]
    for u,v in [(a,c)]*(q-1)+[(b,d)]*(q-1)+[(a+b,c+d)]:
        I[1:] += np.roll(I[:-1],(u,v),axis=(i+1,1+(i+1)%r))
actual=int(I[(r*q,)+(0,)*r])
assert actual==expected
print("independent rank-five minimum check",actual)

# For arbitrary matrix periods, find degrees guaranteed even with both
# endpoint carries fixed to zero, exhaustively for word lengths up to 5.
shifts=[[[tuple(j for j,w in cell) for cell in row] for row in E] for E in Es]
depth=5
common=[(1<<(H*i+1))-1 for i in range(depth+1)]
num=[0]*(depth+1)
def walk(v,i):
    for E in shifts:
        U=[]
        for t in range(q if i<depth else 1):
            z=0
            for s in range(q):
                j,k=E[s][t]
                z |= (v[s]<<j) | (v[s]<<k)
            U.append(z)
        common[i] &= U[0]
        num[i]+=1
        if i<depth:
            walk(U,i+1)
walk([1]+[0]*(q-1),1)
for i in range(1,depth+1):
    print("all words length",i,"tested",num[i],"common 0->0 degrees",
          [j for j in range(H*i+1) if common[i]>>j&1])
```
