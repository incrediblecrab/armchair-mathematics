```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import factorial

N = 35

def top(p):
    return (p[0]+1,)+p[1:] if p else (1,)

def stay(v):
    out = defaultdict(int)
    for p,f in v.items():
        for i in range(1,len(p)):
            if p[i-1]>p[i]:
                out[p[:i]+(p[i]+1,)+p[i+1:]] += f
        out[p+(1,)] += f
    return dict(out)

def dot(v,w):
    return sum(f*w.get(p,0) for p,f in v.items())

rows = [{0:{():1}}]
for s in range(1,N+2):
    row = {}
    for k in range(1,s+1):
        block = stay(rows[-1].get(k,{}))
        for p,f in rows[-1].get(k-1,{}).items():
            t=top(p)
            block[t]=block.get(t,0)+f
        row[k]=block
    assert sum(dot(v,v) for v in row.values())==factorial(s)
    rows.append(row)

# Mark ONE upper-width tableau by its exact first hit r of k, instead
# of taking the earliest/latest hit of all four. e_r is its cohort.
# There are two ways to place a mark in each of H*Y and g*q.
# Test the whole two-parameter family of convex allocations exactly.
groups = defaultdict(dict)
for k in range(2,N+1):
    cohorts = {}
    for s in range(k,N+1):
        v,w = rows[s][k],rows[s][k-1]
        cohorts[s]={top(p):f for p,f in rows[s-1][k-1].items()}
        y={p:rows[s+1][k][top(p)]-f for p,f in w.items()}
        yp={p:rows[s+1][k+1][top(p)]-f for p,f in v.items()}
        H,L,q,g,Y=dot(v,v),dot(w,w),dot(w,y),dot(v,yp),dot(y,y)
        B=H*((s+1)*L-Y)+g*(L+2*q)-(L+q)*q
        for r,e in list(cohorts.items()):
            ae=stay(e)
            yr={p:ae.get(top(p),0) for p in w}
            Hr,gr,qr,Yr=dot(e,v),dot(e,yp),dot(w,yr),dot(y,yr)
            # Signed group = a + theta*b + phi*c.
            a=Hr*((s+1)*L-Y)+gr*L+(2*g-L-q)*qr
            b=Hr*Y-H*Yr
            c=2*(gr*q-g*qr)
            groups[s,k][r]=(a,b,c)
            cohorts[r]=ae
        assert tuple(map(sum,zip(*groups[s,k].values())))==(B,0,0)

def clip(poly,a,b,c):
    out=[]
    for p,q in zip(poly,poly[1:]+poly[:1]):
        u=a+b*p[0]+c*p[1]
        v=a+b*q[0]+c*q[1]
        if u>=0:
            out.append(p)
        if u*v<0:
            f=u/(u-v)
            out.append(tuple(x+f*(y-x) for x,y in zip(p,q)))
    return list(dict.fromkeys(out))

poly=[(F(0),F(0)),(F(1),F(0)),(F(1),F(1)),(F(0),F(1))]
fixed=[(i,j) for i in range(3) for j in range(3)] # parameters i/2,j/2
stats=defaultdict(Counter)
first={}
killed=None
for (s,k),data in sorted(groups.items()):
    for r,(a,b,c) in sorted(data.items()):
        for i,j in fixed:
            z=2*a+i*b+j*c
            stats[i,j][(z>0)-(z<0)]+=1
            if z<0:
                first.setdefault((i,j),(s,k,r,F(z,2)))
        if poly:
            old=poly
            poly=clip(poly,a,b,c)
            if not poly:
                killed=(s,k,r,(a,b,c),old)
    if (s,k) in [(2,2),(3,2),(4,3),(5,3),(7,3)]:
        print("s,k",s,k,"r -> (a,b,c)",sorted(data.items()))

print("2<=k<=s<=",N,"counts (negative,zero,positive) per first-hit cohort")
for ij in fixed:
    print("theta,phi",tuple(F(i,2) for i in ij),
          tuple(stats[ij][v] for v in (-1,0,1)),"first negative",first.get(ij))
print("feasible polygon in [0,1]^2",poly)
print("first incompatible constraint (s,k,r,(a,b,c),prior vertices)",killed)
```
