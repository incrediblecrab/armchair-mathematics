```python
from math import comb
from functools import cache
from collections import Counter

@cache
def ci(v,q=0):
    p=[1]
    for k in (2,)*q+(3,)*(v-q):
        p=[sum(p[j-i] for i in range(k) if 0<=j-i<len(p)) for j in range(len(p)+k-1)]
    return tuple(p)

@cache
def grow(x,i):
    if i==0: return 5 if x else 0
    z=0; n=x
    for j in range(i,0,-1):
        if not n: break
        k=j
        while comb(k+1,j)<=n: k+=1
        n-=comb(k,j); z+=comb(k+1,j+1)
    return z-int(i>=2 and x>0)

@cache
def step(P,i,x,y):
    if i>=len(P)-1:
        return 0<=x<=(P[i] if i<len(P) else 0) and y==0
    return (0<=x<=P[i] and 0<=y<=P[i+1] and y<=grow(x,i)
            and P[i]-x<=grow(P[i+1]-y,len(P)-2-i))

@cache
def ht(v,n):
    return next(q for q in range(v+1) if comb(v+1,2)-comb(v-q+1,2)>=n)

U,V=ci(5),ci(4)
# Enumerate the first five diagonals of nested l-adic layers L_j,
# L_j=R/((I:l^j)+(l)). No assumptions on Jordan type or generic rank.
# The degree-two diagonal (10,4,1) is forced by purity. Take the
# largest possible next term of each layer, subject also to nesting.
@cache
def fourth(h3,link,mixed):
    best=-1; witness=None
    for x0 in range(17):
        for x1 in range(11):
            for x2 in range(5):
                x3=h3-x0-x1-x2
                if x3 not in (0,1): continue
                diag=(x0,x1,x2,x3)
                older=[(1,4,10),(1,4),(1,),()]
                L=[r+(x,) for r,x in zip(older,diag)]
                maxima=[]
                for j,row in enumerate(L):
                    v=row[1] if len(row)>1 else 4
                    if v>4: break
                    q=ht(v,comb(v+1,2)-row[2]) if len(row)>2 else 0
                    P=ci(v,q) if mixed else V
                    i=len(row)-1
                    if any(not (step(P,k,row[k],row[k+1]) if link else
                                row[k+1]<=min(P[k+1] if k+1<len(P) else 0,grow(row[k],k)))
                           for k in range(i)): break
                    cap=(P[i+1] if i+1<len(P) else 0)
                    if j: cap=min(cap,L[j-1][i+1])
                    opt=[y for y in range(cap+1) if (step(P,i,row[-1],y)
                         if link else y<=grow(row[-1],i))]
                    if not opt: break
                    maxima.append(max(opt))
                else:
                    val=sum(maxima)+x3
                    if val>best: best,witness=val,(diag,tuple(maxima)+(x3,))
    return best,witness

for link in (False,True):
    for mixed in (False,True):
        print("Nested layers: links",link,"mixed CI",mixed,
              "max h4 for h3=19..23",[fourth(i,link,mixed)[0] for i in range(19,24)],
              "witness at 23",fourth(23,link,mixed)[1])

def caps(h=(1,5,15)):
    i=len(h)
    if i==8:
        if sum(h)==125 and h[7]<=11: yield h+(0,0,0)
        return
    lo=max(7 if i==7 else 0,125-sum(h)-sum(U[i+1:8]))
    for y in range(lo,min(U[i],125-sum(h))+1):
        if step(U,i-1,h[-1],y): yield from caps(h+(y,))

def ref(a): return tuple(j-x for j,x in zip(U,a[::-1]))
A=list(caps())
for link in (False,True):
    for mixed in (False,True):
        B=[a for a in A if ref(a)[4]<=fourth(ref(a)[3],link,mixed)[0]]
        print("After degree-four necessary layer test",link,mixed,len(B),
              "a6<=7",sum(a[6]<=7 for a in B),"a6=8",sum(a[6]==8 for a in B),
              "by tail",sorted(Counter(a[7] for a in B).items()))
```
