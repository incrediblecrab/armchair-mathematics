```python
from collections import defaultdict
from functools import cache
from itertools import combinations
from math import comb
from fractions import Fraction

T = ((0,2),(2,6),(3,5),(3,6),(6,8),(6,9),(6,10),(6,11),(0,6))
factors = (((0,5),14), ((1,4),1), ((5,7),2), ((7,9),1))
edges = list(combinations(range(12),2))
def cross(e,f):
    a,b=e; c,d=f
    return a<c<b<d or c<a<d<b
def diagonal(e):
    return e[1]-e[0] not in (1,11)
def compatible(t):
    return not any(cross(e,f) for e,f in combinations(t,2))
assert len(T)==9 and compatible(T)
own = [e for e,a in factors]
for e in edges:
    if diagonal(e) and e not in own and compatible(own+[e]):
        own.append(e)
assert len(own)==9 and compatible(own)

# Independent full-rank computation: ordinary exponent tuples, boundary edges
# equal to 1, separator retained, first crossing seed chord used at every step.
zero=(0,)*9
one={zero:1}
def mul(P,Q):
    out=defaultdict(int)
    for x,c in P.items():
        for y,d in Q.items():
            out[tuple(i+j for i,j in zip(x,y))]+=c*d
    return dict(out)
def add(P,Q):
    out=P.copy()
    for x,c in Q.items(): out[x]=out.get(x,0)+c
    return out
@cache
def p(i,j):
    if i>j: return p(j,i)
    if not diagonal((i,j)): return one
    if (i,j) in T: return {tuple(int(e==(i,j)) for e in T):1}
    h=next(h for h,e in enumerate(T) if cross((i,j),e))
    a,b=T[h]
    num=add(mul(p(i,a),p(j,b)),mul(p(i,b),p(j,a)))
    return {x[:h]+(x[h]-1,)+x[h+1:]:v for x,v in num.items()}
for a,b,c,d in combinations(range(12),4):
    assert mul(p(a,c),p(b,d))==add(mul(p(a,b),p(c,d)),mul(p(a,d),p(b,c)))

M=one
for (a,b),power in factors:
    for _ in range(power): M=mul(M,p(a,b))
def deg(e): return sum((-1)**i for i in e)
degree=sum(n*deg(e) for e,n in factors)
assert all(sum(i*deg(e) for i,e in zip(x,T))==degree for x in M)
fixed=(7,-8,6,0,-1,0,-1,-1)
s_num=degree-sum(i*deg(e) for i,e in zip(fixed,T))
assert s_num%2==0 and deg(T[3])==0
s_exp=s_num//2
row={x[3]:c for x,c in M.items()
     if x[:3]==fixed[:3] and x[4:]==fixed[4:]+(s_exp,)}
print("ordered expansion seed",T,"monomial",factors,"containing seed",own)
print("degree",degree,"separator exponent",s_exp,"full expansion terms",len(M))
print("full-rank row",sorted(row.items()))

# The local calculation predicts two contributing resolutions, k=0 and k=1.
# At s=1, x=p02, y=p26, z=p35, t=p36, X=xt, Y=yz:
# p05=(1+X+Y)/(yt), p14=((1+t)(1+y+X)+(1+y)Y)/(XY).
# On the right, the ordered side is the 6-fan and v=7.
def project(P,inds):
    out=defaultdict(int)
    for x,c in P.items():
        assert all(x[i]==0 for i in range(8) if i not in inds)
        out[tuple(x[i] for i in inds)]+=c
    return dict(out)
left=mul(p(1,4),one)
for _ in range(14): left=mul(left,p(0,5))
A=[]; B=[]
for k in range(3):
    leftk=left
    for _ in range(k): leftk=mul(leftk,p(0,5))
    rightk=p(7,9)
    for _ in range(2-k): rightk=mul(rightk,p(0,7))
    lk=project(leftk,(0,1,2,3))
    rk=project(rightk,(4,5,6,7))
    A.append([lk.get((7,-8,6,q),0) for q in (-8,-7,-6)])
    B.append(rk.get((-1,0,-1,-1),0))
G=[sum(comb(2,k)*A[k][i]*B[k] for k in range(3)) for i in range(3)]
assert row==dict(zip((-8,-7,-6),G))
assert G==[102960,25740,6864]
l,c,r=G
print("A by k",A,"B",B,"G",G,"C^2-LR",c*c-l*r,"LR/C^2",Fraction(l*r,c*c))

# Check whether this same object's failure extends to unimodality in this seed.
gaps=valleys=lc_bad=nonempty=0
first_valley=None
for j in range(9):
    lines=defaultdict(dict)
    for x,c in M.items(): lines[x[:j]+x[j+1:]][x[j]]=c
    nonempty+=len(lines)
    for other,line in lines.items():
        lo=min(line); hi=max(line)
        g=[line.get(i,0) for i in range(lo,hi+1)]
        gaps+=int(0 in g)
        lc_bad+=sum(c*c<l*r for l,c,r in zip(g,g[1:],g[2:]))
        down=False
        for a,b in zip(g,g[1:]):
            if down and b>a:
                valleys+=1
                if first_valley is None: first_valley=(j,other,lo,g)
                break
            if a>b: down=True
print("all directions",dict(nonempty=nonempty,lc_bad_triples=lc_bad,
                            gapped_rows=gaps,nonunimodal_rows=valleys),
      "first nonunimodal row",first_valley)
```
