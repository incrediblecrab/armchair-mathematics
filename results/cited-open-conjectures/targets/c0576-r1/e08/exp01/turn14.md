```python
from itertools import combinations, product
from collections import Counter
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

def mask(s): return sum(1 << (int(i)-1) for i in s)
def sub(s,t): return s&t == s
def name(s): return ''.join(str(i+1) for i in range(8) if s>>i&1)
A,B=map(mask,('15','37'))
E=255
points=[1<<i for i in range(8)]
lines=[s for s in range(256) if s.bit_count()==2]
pair=list(map(mask,('15','26','37','48')))
quads=[s|t for s,t in combinations(pair,2) if s|t!=A|B]
planes=sorted(quads+[s for s in range(256) if s.bit_count()==3 and not any(sub(s,t) for t in quads)])
flats=[0]+points+lines+planes+[E]
var=[s for s in lines if s not in (A,B)]+planes
idx={s:i for i,s in enumerate(var)}
tight=set()
strip=set()
for U,G in product(flats,repeat=2):
    if U==G or not sub(U,G): continue
    blocks=[s^U for s in flats if U!=s!=G and sub(U,s) and sub(s,G)]
    def walk(rest,path):
        if not rest:
            d=Counter(path);d[G]-=1;d[U]-=len(path)-1
            da,db=(sum(k for s,k in d.items() if sub(t,s)) for t in (A,B))
            if db: return
            r=tuple((idx[s],d[s]) for s in var if d[s])
            if not r: return
            if not da: tight.add((r,-3*d[E]))
            strip.add((r,-3*d[E]-3*da))
            return
        p=rest&-rest
        for z in blocks:
            if z&p and sub(z,rest): walk(rest^z,path+[z|U])
    walk(U^G,[])

def prepare(rows):
    rows=sorted(rows)
    m=np.zeros((len(rows),len(var)),dtype=int)
    for i,(r,b) in enumerate(rows):
        for j,k in r:m[i,j]=k
    return rows,csr_matrix(m),np.array([b for r,b in rows])
def maxcert(obj,problem):
    rows,M,b=problem
    lp=linprog(-obj,A_ub=M,b_ub=b,bounds=(None,None),method='highs')
    assert lp.success
    primal=[Q(float(x)).limit_denominator(10000) for x in lp.x]
    assert all(sum(primal[j]*k for j,k in r)<=q for r,q in rows)
    d={i:Q(float(-x)).limit_denominator(10000) for i,x in enumerate(lp.ineqlin.marginals) if abs(x)>1e-8}
    lhs=Counter()
    for i,w in d.items():
        assert w>0
        for j,k in rows[i][0]:lhs[j]+=w*k
    assert all(lhs[j]==obj[j] for j in range(len(var)))
    z=sum(rows[i][1]*w for i,w in d.items())
    assert z==sum(x*int(y) for x,y in zip(primal,obj))
    return z,d,primal
problem=prepare(tight)
I=np.eye(len(var),dtype=int)
for rep in ('12','13','24','26','123','124','135','1256','2468'):
    j=idx[mask(rep)]
    lo,dlo,_=maxcert(-I[j],problem)
    hi,dhi,_=maxcert(I[j],problem)
    assert lo==0 and hi==3
    if rep in ('12','123'):
        for label,d in [('lower',dlo),('upper',dhi)]:
            print(rep,label,'certificate: sum of (multiplier, row terms, rhs)')
            for i,w in sorted(d.items()):
                r,b=problem[0][i]
                print(' ',str(w),[(name(var[j]),k) for j,k in r],b)

# Can the exceptional full-interval projection be certified just by
# disjoint partitions, which would remove the need for its larger LP?
near=[h for h in planes if sub(B,h)]
remote=[s for s in var if s in lines and not any(sub(s,h) for h in near)]
target={mask(s):3 for s in ('16','25','2367')}
for s in near+remote:
    j=idx[s];t=target.get(s,0)
    strip.add((((j,1),),t));strip.add((((j,-1),),-t))
edge=list(map(mask,('15','16','25','26')));core=mask('1256')
expected=[3*(sum(sub(l,s) for l in edge)-2*sub(core,s)-sub(A,s)) for s in var]
assert set(expected)=={0,3}
problem=prepare(strip)
sg=np.array([1 if x==0 else -1 for x in expected])
z,d,p=maxcert(sg,problem)
print('negative-slope representative, partition-only relaxation:',
      'rows',len(strip),'exact maximum L1 deviation',z+sum(expected),'dual support',len(d))
if z+sum(expected):
    varying=[]
    for j,s in enumerate(var):
        v,_,_=maxcert(sg[j]*I[j],problem)
        if v!=sg[j]*expected[j]:varying.append((name(s),expected[j],str(sg[j]*v)))
    print('coordinates not forced by partitions:',varying)
else:
    # Try a certificate consisting only of successive single-row substitutions.
    low=[0]*len(var);high=[3]*len(var)
    for s in near+remote:low[idx[s]]=high[idx[s]]=target.get(s,0)
    print('fixed coordinates before propagation:',sum(a==b for a,b in zip(low,high)))
    while True:
        lo,hi=low[:],high[:]
        for r,b in strip:
            slack=b-sum(k*(lo[j] if k>0 else hi[j]) for j,k in r)
            assert slack>=0
            for j,k in r:
                if k>0:high[j]=min(high[j],lo[j]+slack//k)
                else:low[j]=max(low[j],hi[j]-slack//(-k))
        if (lo,hi)==(low,high):break
        print('fixed coordinates after propagation wave:',sum(a==b for a,b in zip(low,high)))
    print('coordinates remaining for a joint certificate:',[name(s) for s,a,b in zip(var,low,high) if a!=b])
```
