```python
from fractions import Fraction as F
from collections import Counter, defaultdict
from functools import cache
from math import prod
import sympy as s

@cache
def parts(d, cap=5):
    if not d:
        return ((),)
    return tuple((a,)+b for a in range(min(d,cap),0,-1) for b in parts(d-a,a))

def dom(a,b):
    return all(sum(a[:i])>=sum(b[:i]) for i in range(1,len(b)+1))

def dim(p):
    return prod(F(5+j-i, p[i]-j+sum(row>j for row in p)-i-1)
                for i in range(len(p)) for j in range(p[i]))

# For homogeneous f of degree r the four entries are f(1^5),
# [x1^r] f, [x1^(r-1) x2] f, and [s_(1^r)] f.
def schur(p):
    r=sum(p)
    h=dim(p)
    return (F(1), F(len(p)==1)/h,
            F(len(p)==1 or p==(r-1,1))/h, F(p==(1,)*r)/h)

def diff(u,v):
    return tuple(x-y for x,y in zip(u,v))

def mul(u,v):
    z,a,b,c=u
    w,h,k,l=v
    return (z*w,a*h,b*h+a*k,c*l)

def L(u):
    z,a,b,c=u
    return z+154*a+224*b-c

generators=[]
for d in range(1,6):
    ps=parts(d)
    for i,p in enumerate(ps):
        generators.append((d,(p,),schur(p)))
        for j,q in enumerate(ps[i+1:],i+1):
            if dom(p,q) and not any(dom(p,v) and dom(v,q) for v in ps[i+1:j]):
                generators.append((d,(p,q),diff(schur(p),schur(q))))

print("basis and functional:",[(p,L(schur(p))) for p in parts(5)])
table=defaultdict(list)
zeros=[]
def visit(lo,left,u,degrees,word):
    if not left:
        y=L(u)
        assert y>=0, (word,y)
        table[tuple(sorted(degrees,reverse=True))].append(y)
        if not y:
            zeros.append(word)
        return
    for i in range(lo,len(generators)):
        r,label,v=generators[i]
        if r>left:
            break
        visit(i,left-r,mul(u,v),degrees+(r,),word+(label,))
visit(0,5,(1,1,0,1),(),())
for ds in parts(5):
    vals=table[ds]
    print("degree pattern, count, zeros, min, smallest positive:",
          ds,len(vals),vals.count(0),str(min(vals)),str(min(v for v in vals if v>0)))
print("total, zeros",sum(map(len,table.values())),len(zeros))
print("zero words",zeros)

# Independent symbolic target check by the principal specialization in Prop. 3.12.
# The hook denominators cancel in P(1^N;t)/P(1^5;t).
N,t=s.symbols('N t')
def spec(p):
    return s.factor(prod((j+(N-i)*t)/(j+(5-i)*t)
                         for i,a in enumerate(p) for j in range(a)))
p,q=(3,2),(3,1,1)
# At N=-1, s_rho(1^N) vanishes except for rho=(1^5), when it is -1.
c1,c2=[s.factor(-spec(a).subs(N,-1)) for a in (p,q)]
LD=s.factor(-(c1-c2))
print("column coefficients:",c1,c2)
print("symbolic L(D(t)):",LD)
half=s.Rational(3,2)
print("at 3/2, bottom coefficients, L(D), and derivative at 1:",
      c1.subs(t,half),c2.subs(t,half),LD.subs(t,half),s.diff(LD,t).subs(t,1))
assert LD.subs(t,half)==-s.Rational(1,4522)
assert s.diff(LD,t).subs(t,1)==-s.Rational(1,525)
```
