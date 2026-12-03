```python
from math import comb
from collections import Counter
from itertools import combinations_with_replacement
from scipy.optimize import linprog
import numpy as np

def ch(n,k): return comb(n,k) if 0<=k<=n else 0
def K(n,j,k):
    return sum((-1)**s*ch(j,s)*ch(n-j,k-s) for s in range(k+1))

# Preferred values p,p+1; record exceptions and solve for both preferred counts.
def hist(M,total,p):
    ex=[v for v in range(-10,11) if 0<(v-p)*(v-p-1)<=20]
    def walk(k,used,m,s,exceptions):
        if k==len(ex):
            b=total-s-(M-m)*p
            if 0<=b<=M-m:
                yield used,(exceptions,M-m-b,b)
            return
        v=ex[k]; cost=(v-p)*(v-p-1)
        for t in range(1+min(M-m,(20-used)//cost)):
            yield from walk(k+1,used+t*cost,m+t,s+t*v,exceptions+((v,t),) if t else exceptions)
    return list(walk(0,0,0,0,()))
H=[hist(ch(14,k),s,p) for k,s,p in [(1,36,2),(3,-80,-1),(5,60,0)]]
D=[Counter(d for d,h in hh) for hh in H]
print("histogram counts by half-defect",[sorted((d//2,n) for d,n in z.items()) for z in D])
print("joint histograms",sum(n*m*D[2][20-d-e] for d,n in D[0].items() for e,m in D[1].items()))

N=[0,6,33,58,26,100,687,1716]
N += [ch(14,k)-N[14-k] for k in range(8,15)]
T=[]
for A in sorted(set(v for _,(exc,a,b) in H[0] for v in
                    ([2]*bool(a)+[3]*bool(b)+[v for v,c in exc]))):
    for B in range(-88,11):
        for t in [0,1]:
            C=16*t-A-B
            h=[0]
            for k in range(14):
                d=A*K(13,0,k)+B*K(13,2,k)+C*K(13,4,k)
                v=d//16-h[-1]+N[k]
                if d%16 or not max(0,N[k+1]-ch(13,k+1))<=v<=min(N[k+1],ch(13,k)):break
                h.append(v)
            else:T.append((A,B,C,t,h))
def pairs(i,j):
    A,B,C,t,u=T[i]; F,G,H,w,v=T[j]
    for e in [0,1]:
        for b in range(-22,11):
            c=8*(t+w-e)-b
            z=[0,0]
            for k in range(13):
                d=b*K(12,1,k)+c*K(12,3,k)
                l=k+2
                x=-d//8-N[k]+u[k]+v[k]-z[k]+u[k+1]+v[k+1]-2*z[k+1]
                cells=[x,u[l]-x,v[l]-x,N[l]-u[l]-v[l]+x]
                caps=[ch(12,l-2),ch(12,l-1),ch(12,l-1),ch(12,l)]
                if d%8 or any(not 0<=y<=m for y,m in zip(cells,caps)):break
                z.append(x)
            else:yield e,b,c,z
U={(i,j):list(pairs(i,j)) for i in range(len(T)) for j in range(i,len(T))}
print("pair profiles",sum(map(len,U.values())),"type pairs",sum(bool(v) for v in U.values()))
# Root consistency: directed edges are counted from i, with exactly 6 one-flips
# negative globally. No exchangeability assumed. Iterate deletion of impossible types.
active=set(range(len(T)))
def root(i):
    *_,t,h=T[i]
    cols=[[1,T[j][3],e,b,c]+z[3:8] for j in active for e,b,c,z in U[min(i,j),max(i,j)]]
    if not cols:return False
    rhs=[13,6-t,h[2],2*T[i][1],4*T[i][2]]+[(l-1)*h[l] for l in range(3,8)]
    L=linprog(np.zeros(len(cols)),A_eq=np.array(cols).T,b_eq=rhs,method='highs')
    return L.success
while True:
    new={i for i in active if root(i)}
    print("root LP alive",[(i,T[i][:4]) for i in sorted(new)])
    if new==active:break
    active=new
# Global multiplicities joined on additive invariants. Cap per row h_i[k] is
# already used but individual vertices need not have identical links.
def side(t,n):
    out=[]
    for I in combinations_with_replacement(sorted(i for i in active if T[i][3]==t),n):
        out.append((sum(T[i][0] for i in I),sum(T[i][1] for i in I),
                    sum((T[i][0]-2)*(T[i][0]-3) for i in I),I))
    return out
from collections import defaultdict
J=defaultdict(list)
for a,b,d,I in side(0,8):J[a,b].append((d,I))
M=[]
for a,b,d,I in side(1,6):
    for e,Z in J[36-a,-240-b]:
        if d+e<=20:M.append((Z,I))
print("whole type multisets",len(M),"first",M[:4])
```
