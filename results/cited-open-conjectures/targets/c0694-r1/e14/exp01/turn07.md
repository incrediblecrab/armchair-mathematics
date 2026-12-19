```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import factorial, isqrt, prod

n,Q=64,4032
sq=(8,)*8
first=(13,11,8,6,6,5,4,3,3,2,1,1,1)
a,c=F(101,112),F(53,6048)
fac=[factorial(i) for i in range(100)]
def beta(p):
    return tuple(x+len(p)-1-i for i,x in enumerate(p))
@cache
def degree(b):
    h=sum(b)-len(b)*(len(b)-1)//2
    v,r=divmod(fac[h]*prod(x-y for x,y in combinations(b,2)),prod(fac[x] for x in b))
    assert not r
    return v
@cache
def dim(p):
    return degree(beta(p))
D,D1=dim(sq),dim(first)

@cache
def strips(p,h):
    out=[]
    def walk(i,left,res):
        if not left:
            out.append(res+p[i:])
        elif i<len(p) and left<=p[i]:
            low=p[i+1] if i+1<len(p) else 0
            for d in range(min(left,p[i]-low)+1):
                walk(i+1,left-d,res+(p[i]-d,))
    walk(0,h,())
    return tuple(out)
def step(H,d):
    B=Counter()
    for p,k in H.items():
        for z in strips(p,d):
            B[z]+=k
    return B

# Reproduce the cheap dominance screen, then take the actual Kostka
# numbers of all its exceptions, rather than approximating their weights.
K={}
for m in range(2,8):
    H={sq:1}
    for t in range(n//m+1):
        for r in range(m-1):
            l=n-t*(m-1)-r
            if l>=t+bool(r):
                K[m,l]=sum(k*sum(dim(z) for z in strips(p,r+1)) if r else k*dim(p)
                           for p,k in H.items())
        H=step(H,m)

def words(rest,cap,p=(),b=1):
    if b%Q==0:
        return
    if b>Q:
        yield p,b,len(p)+rest
    for d in range(min(rest,cap),1,-1):
        yield from words(rest-d,d,p+(d,),b*fac[d])
rows=screened=0
groups=defaultdict(list)
nodes={()}
for blocks,b,l in words(n,7):
    rows+=1
    r=b%Q
    target=r*(Q-r)*D*c.denominator
    mult=Q*b*b*c.numerator
    if mult*K[blocks[0],l]>=target:
        screened+=1
    else:
        big=tuple(x for x in blocks if x>2)
        groups[big].append((len(blocks)-len(big),b,mult,target))
        nodes.update(big[:i] for i in range(1,len(big)+1))
assert (rows,screened)==(26141,25437)

@cache
def twos(p,t):
    return sum(twos(z,t-1) for z in strips(p,2)) if t else dim(p)
sqpasses=[]
left=[]
def visit(key,H):
    for t,b,mult,target in groups.get(key,()):
        exact=sum(k*twos(p,t) for p,k in H.items())
        if mult*exact>=target:
            sqpasses.append(F(mult*exact,target))
        else:
            left.append((key+(2,)*t,b))
    for d in range(3,8):
        if key+(d,) in nodes:
            visit(key+(d,),step(H,d))
visit((),{sq:1})
print("Young rows: dominance screen, extra square passes, residual, largest residual b:",
      screened,len(sqpasses),len(left),max(b for _,b in left),flush=True)
assert rows==screened+len(sqpasses)+len(left)

# Directly certify the residual, without assuming the previous Young-row log.
@cache
def chi(b,p):
    if not p:
        return degree(b)
    v=0
    for i,x in enumerate(b):
        y=x-p[0]
        if y>=0 and y not in b:
            bb=tuple(sorted(b[:i]+b[i+1:]+(y,),reverse=True))
            v+=(-1)**sum(y<z<x for z in b)*chi(bb,p[1:])
    return v
S=14
M=[1]+[0]*n
for d in range(2,n+1):
    N=M.copy()
    for j in range(n+1):
        for u in range(1,(n-j)//d+1):
            N[j+d*u]=max(N[j+d*u],M[j]*d**u*fac[u])
    M=N
tail=isqrt(max(fac[n-j]*M[j] for j in range(S+1,n+1)))
def parts(h,cap):
    if not h:
        yield ()
    for d in range(min(h,cap),0,-1):
        for p in parts(h-d,d):
            yield (d,)+p
small={m:[(tuple(d for d in p if d>1),fac[m]//prod(d**u*fac[u] for d,u in Counter(p).items()))
          for p in parts(m,m)] for m in range(2,8)}
@cache
def merge(p,h):
    return tuple(sorted(p+h,reverse=True)) if sum(p)+sum(h)<=S else None
@cache
def hist(blocks):
    if not blocks:
        return {():1}
    A=Counter()
    for p,k in hist(blocks[1:]).items():
        for h,j in small[blocks[0]]:
            z=merge(p,h)
            if z is not None:
                A[z]+=k*j
    return A
ratios=[]
for blocks,b in left:
    ev=[(p,k) for p,k in hist(blocks).items() if not (sum(p)-len(p))%2]
    unseen=b//2-sum(k for p,k in ev)
    assert unseen>=0
    lower=sum(k*chi(beta(first),p) for p,k in ev)-unseen*tail
    r=b%Q
    ratios.append(F(Q*b*lower,r*(Q-r)*D1)*a)
assert min(ratios)>=1
print("first-orbit residual passes",len(ratios),"minimum exact lower-bound ratio",min(ratios))
print("total certified nontrivial Young rows",rows)
```
