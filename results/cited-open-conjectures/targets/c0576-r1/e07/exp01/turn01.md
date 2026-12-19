```python
from pathlib import Path

src = r'''
from itertools import combinations
from fractions import Fraction as Q
from math import comb
from scipy.optimize import linprog

def bits(x):
    while x:
        b = x & -x
        yield b
        x ^= b

def mask(s):
    return sum(1 << (int(i)-1) for i in s)

def label(f):
    return ".".join(str(b.bit_length()) for b in bits(f)) or "-"

def sub(x,y):
    return (x & y) == x

def original():
    E = 255
    pairs = [17 << i for i in range(4)]
    nonbases = {x|y for x,y in combinations(pairs,2)} - {pairs[0]|pairs[2]}
    def rank(x):
        return min(4,x.bit_count()) - (x in nonbases)
    return {f:rank(f) for f in range(E+1)
            if all(rank(f|e)>rank(f) for e in bits(E^f))}

def extend(R, selected):
    E = max(R)
    p = E+1
    C = set(selected) | {E}
    for f in C:
        assert all(g in C for g in R if sub(f,g))
    for f,g in combinations(C,2):
        j = min((k for k in R if sub(f|g,k)),key=R.get)
        if R[f]+R[g] == R[f&g]+R[j]:
            assert (f&g) in C
    T = {}
    for f,r in R.items():
        if f in C:
            T[f|p] = r
        else:
            T[f] = r
            if not any(R[g]==r+1 and sub(f,g) for g in C):
                T[f|p] = r+1
    return T

def seed(R):
    four = {mask(s) for s in ('15','16','25','26')}
    two = {mask(s) for s in ('36','37')}
    special = {mask(s) for s in ('245','1458')}
    h = {}
    for f,r in R.items():
        if r==4: h[f]=12
        elif r==3:
            h[f] = (10 if f==mask('1256') else
                    4*any(sub(l,f) for l in four)+
                    2*(f in special or any(sub(l,f) for l in two)))
        elif r==2: h[f]=4*(f in four)+2*(f in two)
        else: h[f]=0
    return h

def VP(R,h):
    a=h[max(R)]
    V,P=a**3,comb(a-1,3)
    for f,r in R.items():
        t=h[f]
        if r==3:
            V-=t**3
            P-=comb(t,3)
        if r==2:
            above = [h[g] for g in R if R[g]==3 and sub(f,g)]
            k=len(above)
            delta=a+(k-1)*t-sum(above)
            V+=(k-1)*t**3-3*delta*t*t
            P+=(1-delta)*comb(t,2)+(k-1)*comb(t,3)
    return V,P

def check(R,h,keep=False):
    bad=[]
    good={}
    count=0
    for u in R:
        for g in R:
            if u==g or not sub(u,g): continue
            count+=1
            es=list(bits(g^u))
            budget=h[g]-h[u]
            assert budget>=0
            rows=[f for f in R if u!=f!=g and sub(u,f) and sub(f,g) and h[f]>h[u]]
            w=[Q(0)]*len(es)
            if rows:
                A=[[int(bool(e&f)) for e in es] for f in rows]
                d=[h[f]-h[u] for f in rows]
                res=linprog([1]*len(es),A_ub=[[-x for x in v] for v in A],
                            b_ub=[-x for x in d],bounds=(0,None),method='highs')
                assert res.success,res.message
                rat=lambda x: Q(float(x)).limit_denominator(100000)
                w=list(map(rat,res.x))
                assert min(w)>=0 and all(sum(x*y for x,y in zip(w,v))>=t
                                         for v,t in zip(A,d))
                if sum(w)>budget:
                    y=list(map(rat,-res.ineqlin.marginals))
                    assert min(y)>=0
                    loads=[sum(q*v[j] for q,v in zip(y,A)) for j in range(len(es))]
                    assert max(loads)<=1 and sum(q*t for q,t in zip(y,d))==sum(w)>budget
                    # On rank-gap >=2 intervals, the atoms partition g-u.
                    # Their nonnegative demands justify using loads <= 1.
                    atoms=[f^u for f in R if R[f]==R[u]+1 and sub(u,f) and sub(f,g)]
                    assert R[g]-R[u]>=2 and sum(atoms)==g^u and all(
                        not (i&j) for i,j in combinations(atoms,2))
                    bad.append((u,g,budget,sum(w),{f:q for f,q in zip(rows,y) if q}))
                    continue
            w[0]+=budget-sum(w)
            assert min(w)>=0 and sum(w)==budget
            if keep: good[u,g]={e:q for e,q in zip(es,w) if q}
    return count,bad,good

def branches(R,cut):
    u,g,_,_,y=cut
    out=[]
    for f,k in combinations(y,2):
        if R[f]!=3 or R[k]!=3 or R[f&k]>=2 or y[f]+y[k]<=1: continue
        out.append((f,k))
    return out

def show(R,h):
    count,bad,_=check(R,h)
    print("flats by rank",[list(R.values()).count(i) for i in range(5)],
          "V,P",VP(R,h),"strict intervals",count,"failed",len(bad))
    for b in bad:
        u,g,B,t,y=b
        print(" interval",label(u),label(g),"demand",str(t),"budget",B,
              "dual",[(label(f),str(q)) for f,q in y.items()],
              "pair branches",[(label(f),label(k)) for f,k in branches(R,b)])
    return bad
'''
Path("kv_vamos_ext_1201.py").write_text(src)
from kv_vamos_ext_1201 import *
R=original()
h=seed(R)
show(R,h)
T=extend(R,[mask('357'),mask('1458')])
ht={f:h[f&255] for f in T}
show(T,ht)
```
