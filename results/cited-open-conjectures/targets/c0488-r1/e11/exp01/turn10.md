```python
from math import comb
from functools import cache
from collections import Counter

@cache
def ci(v,q=0):
    p=[1]
    for k in (2,)*q+(3,)*(v-q):
        p=[sum(p[j-t] for t in range(k) if 0<=j-t<len(p)) for j in range(len(p)+k-1)]
    return tuple(p)

@cache
def grow(x,i):
    if i==0: return 5 if x else 0
    n=x; y=0
    for j in range(i,0,-1):
        if not n: break
        k=j
        while comb(k+1,j)<=n: k+=1
        n-=comb(k,j); y+=comb(k+1,j+1)
    return y-int(i>=2 and x>0)

@cache
def step(P,i,x,y):
    if i>=len(P)-1:
        return 0<=x<=(P[i] if i<len(P) else 0) and y==0
    return (0<=x<=P[i] and 0<=y<=P[i+1] and y<=grow(x,i)
            and P[i]-x<=grow(P[i+1]-y,len(P)-2-i))

@cache
def ht(v,n):
    return next(q for q in range(v+1) if comb(v+1,2)-comb(v-q+1,2)>=n)

def fits(h,P,link=True):
    return all((step(P,i,h[i],h[i+1]) if link else
                (0<=h[i]<=(P[i] if i<len(P) else 0) and h[i+1]<=grow(h[i],i)))
               for i in range(len(h)-1)) and h[-1]<=(P[len(h)-1] if len(P)>=len(h) else 0)

U=ci(5)
def refl(a): return tuple(u-x for u,x in zip(U,a[::-1]))

@cache
def tails(i,x,total,t):
    if i==10: return ((),) if total==0 and t==0 else ()
    vals=[]
    for y in range(min(U[i] if i<9 else 0,total)+1):
        if i>=7 and y>t: continue
        if not step(U,i-1,x,y): continue
        nt=t-y if i>=7 else t
        if nt>sum(U[max(7,i+1):9]): continue
        if not 0<=total-y-nt<=sum(U[i+1:7]): continue
        vals.extend((y,)+z for z in tails(i+1,y,total-y,nt))
    return tuple(vals)

A=[(1,5)+v+(0,) for t in range(7,46) for v in tails(2,5,119,t)]
print("Reconstruction checkpoints; historical target 45369, then 11830.")
for link in (False,True):
    for dual in (False,True):
        n=0
        for a in A:
            b=refl(a)
            if fits(a,ci(5,ht(5,15-a[2])),link) and (
                not dual or fits(b,ci(5,ht(5,15-b[2])),link)):
                n+=1
        print("use quadratic height; mixed link",link,"both sides",dual,":",n,flush=True)

# Identify the exact subset of the 9,858 for which the new lemma
# *could newly* destroy the last flag. The trigger is <=7, not <=8.
# A low flag necessarily contains a principal row with g_2=g_5=15.
# Determine the minimum principal middle without assuming unimodality.
G=[]
for y in range(1,31):
    g=(1,5,15,y,y,15,5,1)
    if not fits(g+(0,0,0),U): continue
    for w in range(1,6):
        for x in range(1,comb(w+1,2)+1):
            for f in range(1,y+1):
                D=(1,w,x,f,x,w,1,0)
                C=tuple(g[i]-(D[i-1] if i else 0) for i in range(8))
                if min(C)<0 or not 0<=C[2]<=10: continue
                if fits(D+(0,0,0),ci(w,ht(w,comb(w+1,2)-x))) and fits(
                    C+(0,0,0),ci(4,ht(4,10-C[2]))):
                    G.append(y); break
            else: continue
            break
        else: continue
        break
print("Principal g middle with g2=15:",G)

pure=[a for a in A if a[2]==refl(a)[2]==15 and 7<=a[7]<=11]
g=(1,5,15,min(G),min(G),15,5,1)
low_support=[a for a in pure if all(x<=y for x,y in zip(g,a))]
print("Low-flag necessary support size:",len(low_support))
for cutoff in (7,8):
    exceptional=[a for a in low_support if a[6]<=cutoff]
    print("Possible cap losses if eliminating through shadow",cutoff,":",len(exceptional))
    print("histogram (terminal cap a6, a7):",sorted(Counter((a[6],a[7]) for a in exceptional).items()))
    if exceptional: print("coordinate ranges:",[(min(a[i] for a in exceptional),max(a[i] for a in exceptional)) for i in range(3,8)])
```
