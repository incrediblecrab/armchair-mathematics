```python
from itertools import combinations, product
from math import comb, factorial
from collections import Counter
import sympy as sp

def types(m):
    n = 1 << m
    ordered = Counter()
    for i in range(m+1):
        for j in range(m-i+1):
            for k in range(m-i-j+1):
                l = m-i-j-k                    # counts of 00,01,10,11
                t = tuple(sorted((k+l,j+l,j+k)))
                if t[0]:
                    ordered[t] += factorial(m)//(factorial(i)*factorial(j)*factorial(k)*factorial(l))
    T = sorted(ordered)
    P = [ordered[t]*n//24 for t in T]           # six bases per direction space, n/4 translates
    assert sum(P)*4 == comb(n,3)
    return T,P

def dual(m,T):
    # For the interval {0}<E, write t_h=b_h+s_h. The dual for the
    # residual cover has y>=0 and sum_T mult_T(h)*y_T <= binom(m,h).
    W = [comb(m,h) for h in range(1,m+1)]
    V = {(1,(0,)*len(T))}
    for z in range(1,min(m,len(T))+1):
        for J in combinations(range(len(T)),z):
            for I in combinations(range(m),z):
                A = sp.Matrix([[T[j].count(h+1) for j in J] for h in I])
                if not A.det(): continue
                x = list(A.inv()*sp.Matrix([W[h] for h in I]))
                if min(x)<0: continue
                if any(sum(T[j].count(h+1)*v for j,v in zip(J,x))>W[h] for h in range(m)): continue
                d = int(sp.ilcm(1,*[v.q for v in x]))
                y = [0]*len(T)
                for j,v in zip(J,x): y[j]=int(d*v)
                V.add((d,tuple(y)))
    return sorted(V)

def B2(x): return x*(x-1)//2
def B3(x): return x*(x-1)*(x-2)//6

m=3
n=1<<m
k=(n-2)//2
T,P=types(m)
W=[comb(m,h) for h in range(1,m+1)]
N=[n*w//2 for w in W]
I=[[2*p*t.count(h+1)//N[h] for t,p in zip(T,P)] for h in range(m)]
assert all(sum(row)==k for row in I)
Y=dual(m,T)
print("Hamming types, plane counts, incidences, dual vertices:",T,P,I,Y)

def tree_bound(b):
    parent=list(range(n))
    def root(i):
        while parent[i]!=i: i=parent[i]
        return i
    s=0
    for v in sorted(range(1,n),key=lambda v:-b[v.bit_count()-1]):
        for i in range(n):
            x,y=root(i),root(i^v)
            if x!=y: parent[x]=y; s+=b[v.bit_count()-1]
    return s

cnt=Counter()
mins={}
def record(key,q,desc):
    if key not in mins or q<mins[key][0]:
        mins[key]=(q,desc)

for b in product(range(5),repeat=m):
    tb=tree_bound(b)
    bs=[sum(b[h-1] for h in t) for t in T]
    lo=[max(s,2*max(b[h-1] for h in t)) for s,t in zip(bs,T)]
    for p in product(*(range(v,13) for v in lo)):
        inc=[sum(x*y for x,y in zip(row,p)) for row in I]
        lower=max(n*max(b)//2,n*max(p)//4,max(x-(k-1)*v for x,v in zip(inc,b)))
        deficit=[x-y for x,y in zip(p,bs)]
        lower=max(lower,sum(x*y for x,y in zip(W,b))+max(
            (sum(x*y for x,y in zip(num,deficit))+den-1)//den for den,num in Y))
        cv=sum(t*x**3 for t,x in zip(P,p))+sum(t*(2*(k-1)*v**3-3*v*v*s) for t,v,s in zip(N,b,inc))
        lv=3*sum(t*v*v for t,v in zip(N,b))
        cq=sum(t*B3(x) for t,x in zip(P,p))+sum(t*((2*k-3-s)*B2(v)+2*(k-1)*B3(v)) for t,v,s in zip(N,b,inc))
        lq=sum(t*B2(v) for t,v in zip(N,b))
        for a in range(lower,37):
            V=a**3-lv*a-cv
            Q=B3(a-1)-lq*a-cq
            if V<=0: continue
            desc=(a,b,p,V)
            cnt["big_nef"]+=1
            cnt["negative"]+=Q<0
            cnt["zero"]+=Q==0
            record("all",Q,desc)
            if a<tb:
                cnt["tree_excluded_lift"]+=1
                record("tree_excluded",Q,desc)
                if max(b)>=2: record("tree_excluded_nonunit",Q,desc)
            if a==6 and b==(1,0,0) and p==(2,)*len(T):
                print("cube seed (V,Q):",V,Q)
print("exact box 0<=b<=4, 0<=plane<=12, 0<=a<=36:",dict(cnt),mins)
for m in (4,5,6):
    T,P=types(m)
    print("m, number of direction types, number of planes:",m,len(T),sum(P))
```
