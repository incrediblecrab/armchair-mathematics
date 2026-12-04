```python
from pathlib import Path
from itertools import accumulate
from fractions import Fraction
from collections import Counter
import json

src=Path("/tmp/haglund-q1-szg8sofo/tables.json")
cases=json.loads(src.read_text())
def ceilrat(f):
    return -(-f.numerator//f.denominator)

def scalar_row(b,k,n):
    A=len(b[0])-1
    B=len(b)-1
    D=A+k*B-n
    v=[0]*(D+n+1)
    for j,row in enumerate(b):
        for i,c in enumerate(row):
            v[k*j+i]+=c
    for _ in range(n):
        v=list(accumulate(v))
    assert not any(v[D+1:])
    v=v[:D+1]
    assert v==v[::-1]
    return v

def differences(v):
    while v:
        yield v[0]
        v=[y-x for x,y in zip(v,v[1:])]

def test(r,ix):
    n=sum(r['mu'])
    b,A,B,C,L=(r[h] for h in ('b','A','B','C','L'))
    assert all(v>=0 for v in b[0])
    beta=Fraction(B,2)
    assert Fraction(A-n,2)<=beta-1
    K=ceilrat((n-1)*L*beta**(n-2)/C)
    assert K*(B-2)>=A+n-2
    # By symmetry and unimodality of the q=1 product, its coefficients from
    # k-1 through Bk-n-(k-1) dominate the unrestricted coefficient at k-1.
    # (d+h)/(k+h) <= beta for h>=1 and d <= (A+Bk-n)/2.
    skipped={3,4} if 1<=ix<=48 else {2} if ix==49 else set()
    small=[0,0,0]
    van=[]
    neg=[]
    for k in range(1,A+1):
        if k in skipped: continue
        v=scalar_row(b,k,n)
        if not any(v): van.append(k)
        for d,c in enumerate(v):
            small[(c>0)-(c<0)+1]+=1
            if c<0 and len(neg)<3: neg.append((k,d,c))
    # k>=A+1: d=rk+u, either fixed 0<=u<A, or
    # u=A+x, k=A+1+x+y, x,y>=0. For each region the active
    # terms in the truncated binomial sum are fixed; total degree <= n-1.
    base=A+1
    v={k:scalar_row(b,k,n) for k in range(base,base+n)}
    counts=[[0,0,0],[0,0,0]]
    bad=[]
    def record(tp,loc,c):
        counts[tp][(c>0)-(c<0)+1]+=1
        if c<0 and len(bad)<4: bad.append((tp,loc,str(c)))
    for j in range(B//2+1):
        for u in range(A):
            line=[v[k][j*k+u] for k in range(base,base+n)]
            for a,c in enumerate(differences(line)):
                record(0,(j,u,a),c)
        along_y=[list(differences([v[base+x+y][j*(base+x+y)+A+x]
                                   for y in range(n-x)])) for x in range(n)]
        for t in range(n):
            for a,c in enumerate(differences([along_y[x][t] for x in range(n-t)])):
                record(1,(j,a,t),c)
    d=(A+base*B-n)//2
    return dict(ix=ix,K=K,small=small,van=van,neg=neg,delta=counts,bad=bad,
                checkpoint=[base,d,v[base][d]])

out=[test(r,i) for i,r in enumerate(cases)]
(src.parent/'checks.json').write_text(json.dumps(out))
for ix in [0,49]:
    print("TARGET",out[ix])
tall=out[1:49]
print("TALL cutoff min,max",min(z['K'] for z in tall),max(z['K'] for z in tall))
print("TALL direct neg,zero,pos",*[sum(z['small'][i] for z in tall) for i in range(3)])
print("TALL windows and gaps neg,zero,pos",
      [[sum(z['delta'][j][i] for z in tall) for i in range(3)] for j in range(2)])
print("TALL bad targets",[(z['ix'],z['bad'][:1],z['neg'][:1]) for z in tall if z['bad'] or z['neg']])
print("TALL vanishing k profiles",Counter(tuple(z['van']) for z in tall))
print("TALL witness",out[17])
```
