```python
from collections import Counter
from itertools import product
from functools import reduce
import sympy as S

# Separate the common factors [k]...[k+b-5] (columns j>=5).
# The remaining factors have index i*(b-4)+j*(k-4)+c.
def cells(s):
    return [(i,j,s[i-1]-j,sum(v>=j for v in s[i:]))
            for i in range(1,len(s)+1) for j in range(1,s[i-1]+1)]
def term(r,v,w):
    tau=(4,2,2,1)
    nu=tuple(x for x in (r,2,v,w) if x)
    changed={j for j in range(1,5)
             if sum(x>=j for x in tau)!=sum(x>=j for x in nu)}
    f=Counter()
    for s,sgn in ((tau,1),(nu,-1)):
        for i,j,arm,leg in cells(s):
            u=int(sgn==1 and i==1)
            t=leg+int(j in changed)
            c=arm+int(j not in changed)+4*t
            f[u,t,c]+=sgn
    for i,j,_,_ in cells(nu):
        f[0,i,4*i-j+1]+=1
    return nu, (-1)**(7-sum(nu)), sum(x*(x-1)//2 for x in nu), f

terms=[term(r,v,w) for r,v,w in product(range(2,5),(1,2),(0,1))
       if r+2+v+w<=7]
keys=set().union(*(set(f) for _,_,_,f in terms))
g={m:min(f[m] for _,_,_,f in terms) for m in keys}
print("common numerator:",sorted((m,e) for m,e in g.items() if e>0))
print("common denominator:",sorted((m,-e) for m,e in g.items() if e<0))
print("remaining factors per term:",9-sum(g.values()),flush=True)
B,T,q=S.symbols('B T q')
R=S.Poly(0,B,T,q)
for nu,sign,d,f in terms:
    V=S.Poly(sign*q**d,B,T,q)
    for (i,j,c) in keys:
        e=f[i,j,c]-g[i,j,c]
        if e:
            V*=S.Poly(1-B**i*T**j*q**c,B,T,q)**e
    R+=V
# R encodes the signed sum, with B=q^(b-4), T=q^(k-4).
# Pull out simple factors by exact multivariate polynomial division.
extracted=[]
def pull(label,expr):
    global R
    h=S.Poly(expr,B,T,q)
    n=0
    while True:
        t,rem=divmod(R,h)
        if rem: break
        R=t
        n+=1
    if n: extracted.append((label,n))
pull("q",q)
for i in range(1,15):
    pull(("cyclotomic",i),S.cyclotomic_poly(i,q))
for i,j in product(range(2),range(1,6)):
    for c in range(0,27):
        pull((i,j,c),1-B**i*T**j*q**c)
for c in range(0,22):
    pull((1,0,c),1-B*q**c)
print("extracted:",extracted)
print("remaining multidegree:",R.degree_list(),"terms:",len(R.terms()),flush=True)
print("B-layers factored:")
for (i,),coef in S.Poly(R.as_expr(),B).terms():
    z=S.factor_list(coef)
    print(i,"scalar",z[0],"factors",[(str(h) if len(str(h))<=500 else
        ("terms",len(S.Poly(h,T,q).terms()),"degrees",S.Poly(h,T,q).degree_list()),e)
        for h,e in z[1]],flush=True)
print("k=4 residual:",S.factor(R.as_expr().subs(T,1)),flush=True)
```
