```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import gcd

D = 8
T = ((1,3),(0,3),(0,4),(4,8),(5,8),(5,7),(0,8))
targets = ((2,6),(2,9),(6,9),(2,5))
paths = ((1,2,3,4,5,6),(1,2,3,7),(6,5,4,7),(1,2,3,4))
arrows = ((1,2),(3,2),(3,4),(4,7),(7,3),(5,4),(5,6))
E = tuple(64**i for i in range(7))
bias = 32 * sum(E)
def digit(k,j):
    return ((k // E[j]) % 64) - 32
def unpack(k):
    return tuple(digit(k,j) for j in range(7))
def g(p):
    r,s,t,d = p
    return (-r-s-d,r+s+d,-r-d,r,-r-t,0,-s)
def mul(P,Q):
    R = defaultdict(int)
    for k,c in P.items():
        for l,b in Q.items():
            R[k+l] += c*b
    return R
def cross(a,b,c,d):
    return a<c<b<d or c<a<d<b

@cache
def pto(a,b):
    if a>b:
        return pto(b,a)
    if b-a==1 or (a,b)==(0,9):
        return {0:1}
    if (a,b) in T:
        return {E[T.index((a,b))]:1}
    for i,(c,d) in enumerate(T):
        if cross(a,b,c,d):
            U=mul(pto(a,c),pto(b,d))
            V=mul(pto(a,d),pto(b,c))
            for k,v in V.items():
                U[k]+=v
            return {k-E[i]:v for k,v in U.items()}
    raise ValueError((a,b))

B = [[0]*7 for _ in E]
for i,j in arrows:
    B[i-1][j-1]=1
    B[j-1][i-1]=-1
factors=[]
for m,(path,arc) in enumerate(zip(paths,targets)):
    shift=g(tuple(int(j==m) for j in range(4)))
    P=Counter()
    for bits in product(range(2),repeat=len(path)):
        v=dict(zip(path,bits))
        if any(v[i]<v[j] for i,j in arrows if i in v and j in v):
            continue
        a=tuple(shift[i]+sum(b*v.get(j,0) for j,b in enumerate(B[i],1)) for i in range(7))
        assert all(abs(z)*D<31 for z in a)
        P[sum(z*e for z,e in zip(a,E))]+=1
    assert P==pto(*arc), ("path/Ptolemy mismatch",arc)
    factors.append(P)
print("Ptolemy-verified factor term counts and masses:",[(len(P),sum(P.values())) for P in factors],flush=True)

w=(-1,0,1,1,0,-1,1)
assert all(sum(b*z for b,z in zip(row,w))==0 for row in B)
def rep(p,a):
    y=[x-z for x,z in zip(a,g(p))]
    return (-y[1]-y[6], y[0], y[6], 0, -y[5], y[4], y[0]-y[2])

stats=[[0]*5 for _ in range(D+1)]
best={}
def check(P,p):
    n=sum(p)
    stats[n][0]+=1
    stats[n][1]+=len(P)
    for j in (1,4):
        rows=defaultdict(dict)
        for k,b in P.items():
            q=digit(k,j)
            rows[k-q*E[j]][q]=b
        stats[n][2]+=len(rows)
        for key,row in rows.items():
            lo,hi=min(row),max(row)
            if hi-lo<2:
                continue
            vals=[row.get(q,0) for q in range(lo,hi+1)]
            gap=0 in vals
            down=False
            nonuni=False
            for a,b in zip(vals,vals[1:]):
                nonuni |= down and b>a
                down |= a>b
            stats[n][3]+=len(vals)-2
            stats[n][4]+=gap
            bad=next((i for i in range(1,len(vals)-1) if vals[i]**2<vals[i-1]*vals[i+1]),None)
            if bad is not None or nonuni or gap:
                i=bad if bad is not None else vals.index(0)
                a=unpack(key+(lo+i)*E[j])
                print("DEFECT powers,j,alpha,v0,start,full slice,LC failure,nonunimodal,gap:",
                      p,j+1,a,rep(p,a),lo,vals,bad is not None,nonuni,gap,flush=True)
                raise SystemExit
            if min(p)>0:
                for i in range(1,len(vals)-1):
                    num,den=vals[i]**2,vals[i-1]*vals[i+1]
                    old=best.get((n,j))
                    if old is None or num*old[1]<den*old[0]:
                        a=unpack(key+(lo+i)*E[j])
                        best[n,j]=(num,den,p,a,rep(p,a),lo,vals)
def walk(P,p,start):
    check(P,p)
    if sum(p)==D:
        return
    for m in range(start,4):
        pp=list(p)
        pp[m]+=1
        walk(mul(P,factors[m]),tuple(pp),m)
walk({bias:1},(0,0,0,0),0)
print("degree : powers, Laurent support points, nonempty slices in directions 2/5, interior triples, gapped slices")
for n,s in enumerate(stats):
    print(n,":",*s)
print("Smallest positive-interior LC ratios among all-four-positive powers:")
for (n,j),(b2,ac,p,a,v,lo,vals) in sorted(best.items()):
    h=gcd(b2,ac)
    print(n,j+1,(b2//h,ac//h),"powers",p,"alpha",a,"v0",v,"start",lo,"slice",vals)
```
