```python
from math import comb
from itertools import product, combinations_with_replacement as cwr
from collections import Counter

def C(n,k): return comb(n,k) if 0<=k<=n else 0
def K(n,j,k): return sum((-1)**s*C(j,s)*C(n-j,k-s) for s in range(j+1))
N=[0,6,33,58,26,100,687,1716]
N+= [C(14,k)-N[14-k] for k in range(8,15)]

# Check by a second method: condition on actual values on the distinguished
# coordinates. The restricted level totals are obtained by exact intersection
# via inclusion-exclusion, without using the previous count recurrence.
def test(r,tot,details=False):
    m=(1<<r)-1
    out=[]
    for x in range(m+1):
        a=[0]*6
        for u in range(m+1):
            v=[sum((-1)**((w^u).bit_count())*tot[w][j]
                   for w in range(m+1) if w&u==u) for j in range(3)]
            for j,d in enumerate((1,3,5)):
                if d>=u.bit_count():
                    a[d-u.bit_count()]+=(-1)**((x&u).bit_count())*v[j]
                else: assert v[j]==0
        for k in range(15-r):
            num=16*C(14-r,k)-sum(y*K(14-r,j,k) for j,y in enumerate(a))
            if num%32 or not 0<=num<=32*C(14-r,k):
                return (x,k,num,32*C(14-r,k)) if details else False
            if k==0:out.append(num//32)
    return out if details else True
G=(36,-80,60)
T=[]
for A,B,t in product(range(-2,8),range(-90,11),range(2)):
    if (A-2)*(A-3)>20:continue
    V=(A,B,16*t-A-B)
    if test(1,[G,V]):T.append((V,t))
assert len(T)==17
P={}
for i,j in cwr(range(len(T)),2):
    opts=[]
    for b,e in product(range(-22,11),range(2)):
        c=8*(T[i][1]+T[j][1]-e)-b
        if test(2,[G,T[i][0],T[j][0],(0,b,c)]): opts.append((b,c,e))
    P[i,j]=opts
def pairs(i,j):return P[min(i,j),max(i,j)]
print("types and pair profiles",len(T),sum(map(len,P.values())))
# Recheck previous root certificates with inclusive safe search bounds.
cuts=[{0:(0,0,0,1,0),1:(0,0,1,0,0),3:(0,0,0,1,0),5:(0,-6,-1,0,4),
       7:(4,-4,-1,0,-2),11:(17,0,0,17,-48),13:(0,0,0,0,-1),
       14:(0,0,0,-1,0),15:(0,0,-1,4,-4),16:(0,0,0,1,0)},
      {4:(0,0,0,1,0),6:(0,0,0,1,-2)},{12:(-1,-1,0,0,-2)}]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
S=set(range(len(T)))
for rd in cuts:
    for i,w in rd.items():
        (A,B,_),t=T[i]
        h2=(16*13-sum(v*K(13,d,1) for d,v in enumerate(
            [-A,36-A,-B,-80-B,-T[i][0][2],60-T[i][0][2]])))//32
        cols=[(T[j][1],*T[j][0][:2],b,e) for j in S for b,c,e in pairs(i,j)]
        tar=(6-t,36-A,-240-B,2*B,h2)
        assert not cols or 13*max(dot(w,x) for x in cols)<dot(w,tar)
    S-=rd.keys()
M=[Counter(I) for I in cwr(sorted(S),14) if
   tuple(sum(x) for x in zip(*[(T[i][1],*T[i][0][:2]) for i in I]))==(6,36,-240)]
print("exact root survivors",M,flush=True)
for mult in M:
    for ids in cwr(sorted(mult),3):
        if Counter(ids)-mult:continue
        i,j,k=ids
        opts=[]
        for p,q,r in product(pairs(i,j),pairs(i,k),pairs(j,k)):
            s=sum(T[t][1] for t in ids)-p[2]-q[2]-r[2]
            for a,w in product(range(-5,5),range(2)):
                c=4*(s+w)-a
                if test(3,[G,T[i][0],T[j][0],(0,*p[:2]),T[k][0],
                           (0,*q[:2]),(0,*r[:2]),(0,a,c)]):
                    opts.append((p,q,r,a,c))
        print(ids,len(opts), [(row[3],row[4]) for row in opts])
```

