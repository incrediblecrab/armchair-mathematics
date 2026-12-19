```python
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb
import sympy as sp

T = ((0,2),(2,4),(0,4),(4,6),(6,8),(4,8),(0,8),(8,10))
A, B = (2,8), (4,7)
a,b,c,d,e,f,g,h = units = [sp.eye(8)[:,i] for i in range(8)]
t,v = a+f-g-b, d-f
A0,B0 = g+b-c, f-e
# Formal colors P,Q,R,J,K,L are g/A,A/(a*h),g,f/A,A*B/b,B.
basis = sp.Matrix.hstack(t,v,g-A0,A0-a-h,g,f-A0,A0+B0-b,B0)
assert abs(basis.det()) == 1
rows = basis.inv()
irow,hrow,p,q,z,j,k,l = (rows.row(n) for n in range(8))
print("basis determinant:",basis.det())
print("seed-coordinate slopes, for top1,bottom1,top2,bottom2:",
      [tuple(map(int,row)) for row in (-p+q-j+k,irow,k+l,hrow)])
for top,bot in ((-p+q-j+k,irow),(k+l,hrow)):
    assert all(not (x and y) for x,y in zip(top,bot))

zero = sp.zeros(8,1)
# For each residual arc: base prefactor, extra power of (1+t), colors.
spec = {
    (1,8): (A0-a,1,(0,)),     (0,9): (-h,0,(2,)),
    (1,9): (-g,0,(0,1,2)),    (1,10):(h-g,0,(0,1)),
    (2,10):(a+h-g,0,(1,)),    (2,9):(a-g,0,(1,2)),
    (3,8): (A0-b,1,(3,)),     (2,7):(b-f,0,(4,)),
    (3,7): (-f,0,(3,4)),      (5,7):(-d,0,(5,)),
}
def cross(x,y):
    i,j=x; k,l=y
    return i<k<j<l or k<i<l<j
eligible = {x for x in combinations(range(11),2) if x[1]-x[0] not in (1,10)
            and not cross(x,A) and not cross(x,B)}
assert eligible-set(T)-{A,B} == set(spec)

order = ((1,0),(1,2),(4,3))  # parent required if its child is present
def ideals(colors):
    return [frozenset(s) for n in range(len(colors)+1) for s in combinations(colors,n)
            if all(y not in s or x not in colors or x in s for x,y in order)]

# Check the local building blocks of the all-powers argument: for fixed
# intersection and union, all pair-splittings assign whole interval components.
intervals = set()
pairs = 0
for _,_,colors in spec.values():
    ids = ideals(colors)
    groups = Counter((S&T,S|T) for S,T in product(ids,repeat=2))
    for (intersection,union),count in groups.items():
        rem = set(union-intersection)
        ncomp = 0
        while rem:
            C = {rem.pop()}
            while True:
                more = {y for x,y in order+tuple((y,x) for x,y in order)
                        if x in C and y in rem}
                if not more:
                    break
                rem -= more
                C |= more
            assert len(C) == max(C)-min(C)+1
            intervals.add((min(C),max(C)))
            ncomp += 1
        assert count == 2**ncomp
        pairs += count
print("ordered ideal pairs checked:",pairs,"component intervals:",sorted(intervals))

packunit = [128**i for i in range(8)]
def pack(vec):
    return sum(int(x)*u for x,u in zip(vec,packunit))
def unpack(n):
    ans = []
    for _ in range(8):
        n,r = divmod(n+64,128)
        ans.append(r-64)
    assert n == 0
    return tuple(ans)
def mul(F,G):
    ans = Counter()
    for x,u in F.items():
        for y,vv in G.items():
            ans[x+y] += u*vv
    return ans
@cache
def arc(i,jj):
    if i>jj:
        return arc(jj,i)
    if jj-i in (1,10):
        return Counter({0:1})
    if (i,jj) in T:
        return Counter({packunit[T.index((i,jj))]:1})
    k,ll = next(s for s in T if cross(s,(i,jj)))
    rhs = mul(arc(i,k),arc(jj,ll))+mul(arc(i,ll),arc(jj,k))
    return Counter({x-packunit[T.index((k,ll))]:b for x,b in rhs.items()})

ub = [pack(basis[:,n]) for n in range(8)]
def calculate(N,r,s):
    pref = pack(r*A0+s*B0)
    rho = r
    F = Counter({(0,)*6:1})
    for diag in N:
        base,extra,colors = spec[diag]
        pref += pack(base)
        rho += extra
        G = Counter()
        for I in ideals(colors):
            for point,val in F.items():
                G[tuple(x+int(n in I) for n,x in enumerate(point))] += val
        F = G
    result = {}
    for pt,weight in F.items():
        P,Q,R,J,K,L = pt
        top1,top2 = rho-P+Q-J+K,s+K+L
        assert min(top1,top2)>=0
        off = pref+sum(x*y for x,y in zip(pt,ub[2:]))
        for i,hh in product(range(top1+1),range(top2+1)):
            key = off+i*ub[0]+hh*ub[1]
            assert key not in result
            result[key] = weight*comb(top1,i)*comb(top2,hh)
    direct = Counter({0:1})
    for diag in N+(A,)*r+(B,)*s:
        direct = mul(direct,arc(*diag))
    assert result == direct
    return pref,result

for diag in spec:
    calculate((diag,),0,0)
for N in (((1,9),(1,10),(2,9),(3,7),(2,7),(5,7)),
          ((1,8),(0,9),(1,9),(3,8),(3,7),(5,7))):
    assert all(not cross(x,y) for x,y in combinations(N+(A,B),2))
    _,res = calculate(N,3,4)
    print("mixed N:",N,"r=3,s=4; direct finite Laurent terms matched:",len(res))

N = ((1,9),(1,9),(3,7),(3,7))
pref,res = calculate(N,2,2)
pt = (2,2,2,2,0,0,2,0)  # i,h,P,Q,R,J,K,L
first = pref+sum(b*x for b,x in zip(ub,pt))
row = [(unpack(x)[5],c) for x,c in res.items()
       if (x-first)==(unpack(x)[5]-unpack(first)[5])*packunit[5]]
print("p48 finite slice for p28^2 p47^2 p19^2 p37^2:",
      "first vector",unpack(first),"row",sorted(row))
assert [c for _,c in sorted(row)] == [36,288,36]
```
