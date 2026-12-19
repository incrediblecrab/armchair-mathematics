```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from math import gcd

# Prove a uniform bound, not just a bounded-height search. Work in the
# outer cone imposed by [0,L], [p,H], [L,E] in Definition 1.1.
def R(q):
    g=q*q+q+1
    return [(0,0,0,1,0,0),(0,0,0,0,1,0),(0,0,0,0,0,1),
            (0,1,0,-q,-1,0),(0,1,0,0,-q-1,0),
            (0,0,1,0,-g,0),(0,0,1,0,-q*q,-1),
            (1,-g,0,g-1,0,0),(1,-q*q,-1,0,q*q,0),
            (1,0,-q-1,0,0,q)]
def cofactors(q, subsets):
    r=R(q)
    @lru_cache(None)
    def det(I,J):
        if not I: return 1
        return sum((-1)**k*r[I[0]][j]*det(I[1:],J[:k]+J[k+1:])
                   for k,j in enumerate(J) if r[I[0]][j])
    J=tuple(range(6))
    return {I:tuple((-1)**j*det(I,J[:j]+J[j+1:]) for j in J) for I in subsets}
def differences(values):
    out=[]
    while values:
        out.append(values[0])
        values=[b-a for a,b in zip(values,values[1:])]
    return out
def strict_sign(values):
    c=differences(values)
    if not any(c): return 0
    if c[0]>0 and min(c)>=0: return 1
    if c[0]<0 and max(c)<=0: return -1
    return None
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def add(x,y): return tuple(a+b for a,b in zip(x,y))
Is=list(combinations(range(10),5))
# Six-column minors have q-degree at most 12. Newton coefficients
# of one sign certify the sign on *all integers* q>=2.
qs=range(2,15)
raw=[cofactors(q,Is) for q in qs]
classes={}
zero_a=infeasible=feasible=0
for I in Is:
    vs=[v[I] for v in raw]
    orient=strict_sign([v[0] for v in vs])
    assert orient is not None, ("orientation",I)
    if not orient:
        zero_a+=1
        continue
    signs=[strict_sign([orient*dot(R(q)[i],v) for q,v in zip(qs,vs)])
           for i in range(10)]
    if -1 in signs:
        infeasible+=1
        continue
    assert None not in signs, ("feasibility",I,signs)
    feasible+=1
    act=tuple(i for i,s in enumerate(signs) if s==0)
    classes.setdefault(act,(I,orient))
print("5-row subsets: zero a, infeasible, feasible, distinct rays:",
      zero_a,infeasible,feasible,len(classes))
templates=list(classes.values())
print("Oriented cofactor templates:",templates)

def cubic(q,v,e):
    a,h,j,x,y,z=v
    g=q*q+q+1
    f=(a-e)*(a-2*e)*(a-3*e)
    for count,t in ((q**4*g,h),(q+1,j)):
        f-=count*t*(t-e)*(t-2*e)
    for count,b,t,s in ((q**6,g-1,x,a-g*h),
                        (q*q*(q+1)*g,q*q,y,a-q*q*h-j),
                        (1,q,z,a-(q+1)*j)):
        f-=count*t*(t-e)*(3*(s+b*t-e)-b*(t-2*e))
    return f

# For n=a-z >= 2q², use G(v)=F((2q²+u)v, a-z) with u=n-2q².
# G is a ternary-polarizable homogeneous cubic in the divisor v.
# Every polarized ray triple is polynomial of degree <=44 in q
# (cofactors <=10, scaled cofactors <=12, orbit/incidence factors <=8)
# and <=3 in u. Certify via its bivariate Newton coefficients.
m=len(templates)
triples=list(combinations_with_replacement(range(m),3))
table={T:[[] for _ in range(4)] for T in triples}
for q in range(2,47):
    rr=cofactors(q,[I for I,s in templates])
    vs=[tuple(s*t for t in rr[I]) for I,s in templates]
    pairs={(i,j):add(vs[i],vs[j])
           for i,j in combinations_with_replacement(range(m),2)}
    sums=[add(pairs[i,j],vs[k]) for i,j,k in triples]
    keys=set(vs)|set(pairs.values())|set(sums)
    for u in range(4):
        t=2*q*q+u
        val={v:cubic(q,tuple(t*x for x in v),v[0]-v[5]) for v in keys}
        for T,total in zip(triples,sums):
            i,j,k=T
            table[T][u].append(val[total]+val[vs[i]]+val[vs[j]]+val[vs[k]]
                               -val[pairs[i,j]]-val[pairs[i,k]]-val[pairs[j,k]])
bad=[]
negative=positive=zero=0
for T,rows in table.items():
    for k,col in enumerate(zip(*(differences(row) for row in rows))):
        for l,c in enumerate(differences(list(col))):
            if c<0:
                negative+=1
                if len(bad)<5: bad.append((T,k,l,c))
            elif c: positive+=1
            else: zero+=1
print("Polarized triples; negative, positive, zero Newton coefficients:",
      len(triples),negative,positive,zero)
print("First obstructions:",bad)
```
