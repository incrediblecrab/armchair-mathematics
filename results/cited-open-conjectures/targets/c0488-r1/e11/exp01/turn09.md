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
    n=x; y=0
    for j in range(i,0,-1):
        if not n: break
        k=j
        while comb(k+1,j)<=n: k+=1
        n-=comb(k,j); y+=comb(k+1,j+1)
    return y-int(i>=2 and x>0)

@cache
def ht(v,n):
    return next(q for q in range(v+1) if comb(v+1,2)-comb(v-q+1,2)>=n)

@cache
def step(P,i,x,y):
    if i>=len(P)-1:
        return 0<=x<=(P[i] if i<len(P) else 0) and y==0
    return (0<=x<=P[i] and 0<=y<=P[i+1] and y<=grow(x,i)
            and P[i]-x<=grow(P[i+1]-y,len(P)-2-i))

U=ci(5)
def refl(a): return tuple(u-x for u,x in zip(U,a[::-1]))

# Rebuild the historical paired-growth stage without assuming purity or
# its terminal tail bound. Each side has length >81, hence embedding dim 5.
@cache
def tails(i,x,total,t):
    if i==10:
        return ((),) if total==0 and t==0 else ()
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
print("Rebuilt paired-growth stage:",len(A),"(historical target 45369)",flush=True)
print("Distribution by (a2,b2):",sorted(Counter((a[2],refl(a)[2]) for a in A).items()),flush=True)

# Degree-by-degree exact feasibility for one unrestricted hyperplane.
# The surviving rows here are only a superset unless a historical stage
# can actually be identified. D and C are both quotients of the parent.
@cache
def allowed(P,i,x):
    return tuple(y for y in range((P[i+1] if i+1<len(P) else 0)+1)
                 if step(P,i,x,y))

@cache
def split(h):
    h2=h[2]; n=15-h2; q=ht(5,n)
    for w in range(max(0,h2-10),6):
        c2=h2-w
        if not 0<=c2<=10: continue
        Q=ci(4,max(ht(4,10-c2),q-1))
        for d2 in range(min(comb(w+1,2),h2,h[3])+1):
            c3=h[3]-d2
            P=ci(w,max(ht(w,comb(w+1,2)-d2),q-(5-w)))
            if not (step(P,1,w,d2) and step(Q,2,c2,c3)): continue
            states={(d2,c3)}
            for i in range(3,10):
                nxt=set()
                for old,c in states:
                    for d in allowed(P,i-1,old):
                        if d>min(h[i],h[i+1]): break
                        cn=h[i+1]-d
                        if step(Q,i,c,cn): nxt.add((d,cn))
                states=nxt
                if not states: break
            if states: return True
    return False

def pstats(label,rows):
    pure=[a for a in rows if a[2]==15 and refl(a)[2]==15 and 7<=a[7]<=11]
    print(label,len(rows),"pure/known tail range",len(pure),
          "pure a6<=7",sum(a[6]<=7 for a in pure),
          "pure a6=8",sum(a[6]==8 for a in pure),flush=True)

B=[a for a in A if split(refl(a))]
pstats("point-side unrestricted split",B)
C=[a for a in B if split(a)]
pstats("both sides unrestricted split",C)
print("Historical stages to identify:",(45369,11830,11827,9817,5594,2004))
```
