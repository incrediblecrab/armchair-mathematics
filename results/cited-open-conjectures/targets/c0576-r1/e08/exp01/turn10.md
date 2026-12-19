```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from math import comb

def mask(s): return sum(1<<(int(x)-1) for x in s)
def sub(s,t): return s&t==s
def name(s): return ''.join(str(i+1) for i in range(8) if s>>i&1)
A,B=map(mask,('15','37')); E=255
pt=[1<<i for i in range(8)]
L=[s for s in range(256) if s.bit_count()==2]
pair=list(map(mask,('15','26','37','48')))
quads=[s|t for s,t in combinations(pair,2) if s|t!=A|B]
H=sorted(quads+[s for s in range(256) if s.bit_count()==3 and not any(sub(s,t) for t in quads)])
F=[0]+pt+L+H+[E]; ll=[s for s in L if s not in (A,B)]; var=ll+H
vid={s:i for i,s in enumerate(var)}; vi=len(var); n=vi+1
inc={s:[h for h in H if sub(s,h)] for s in L}
S=inc[B]+[s for s in ll if not set(inc[s])&set(inc[B])]
target={mask(s):3 for s in ('16','25','2367')}
edge=list(map(mask,('15','16','25','26'))); core=mask('1256')
def fheight(s):return sum(sub(e,s) for e in edge)-2*sub(core,s)
def yheight(s):return int(sub(B,s))
expected={s:3*(fheight(s)-sub(A,s)) for s in var}
assert set(expected.values())=={0,3} and all(expected[s]==target.get(s,0) for s in S)

intervals=[(U,G,[s for s in F if s!=U and s!=G and sub(U,s) and sub(s,G)])
           for U,G in product(F,repeat=2) if U!=G and sub(U,G)]
def flag_witness(height):
    cnt=Counter()
    for U,G,mid in intervals:
        elems=[p for p in pt if sub(p,G^U)]
        total=height(G)-height(U)
        for w in combinations_with_replacement(elems,total):
            if all(sum(sub(p,s) for p in w)>=height(s)-height(U) for s in mid):
                cnt[total]+=1
                break
        else:raise AssertionError((name(U),name(G)))
    return sorted(cnt.items())
print('all interval integer witnesses for F and Y_37 by total weight:',
      flag_witness(fheight),flag_witness(yheight),flush=True)

# Full rational projection with u=3, v>=3 and a fixed negative-slope restriction.
# Eliminate each interval's total-weight equation using its last atom.
# All remaining variables are free; every inequality is recorded as row*x <= rhs.
rows=[];rhs=[]
def add(d,b):
    rows.append({j:k for j,k in d.items() if k});rhs.append(b)
def addh(d,s,k):
    if s in vid:d[vid[s]]+=k
    if sub(B,s):d[vi]+=k
    return k*(3*(s==E)+3*int(sub(A,s)))
for s in var:
    add({vid[s]:-1},0);add({vid[s]:1},3)
for s in S:
    t=target.get(s,0);add({vid[s]:1},t);add({vid[s]:-1},-t)
add({vi:-1},-3)
for U,G,mid in intervals:
    if not mid:continue
    atoms=[s for s in mid if not any(t!=s and sub(t,s) for t in mid)]
    assert sum(s^U for s in atoms)==G^U and all(
        not ((s^U)&(t^U)) for s,t in combinations(atoms,2))
    allocated=list(range(n,n+len(atoms)-1)); n+=len(allocated)
    for s in mid:
        d=Counter()
        c=addh(d,s,1)+addh(d,U,-1)
        if sub(atoms[-1],s):
            c+=addh(d,G,-1)+addh(d,U,1)
            for i,t in zip(allocated,atoms):
                if not sub(t,s):d[i]+=1
        else:
            for i,t in zip(allocated,atoms):
                if sub(t,s):d[i]-=1
        add(d,-c)
rr=[];cc=[];dd=[]
for j,row in enumerate(rows):
    for i,k in row.items():rr.append(j);cc.append(i);dd.append(k)
M=csr_matrix((dd,(rr,cc)),shape=(len(rows),n)); bvec=np.array(rhs)
def optimum(obj):
    co=np.zeros(n,dtype=int)
    for i,k in obj.items():co[i]=k
    res=linprog(-co,A_ub=M,b_ub=bvec,bounds=(None,None),method='highs')
    if not res.success:raise RuntimeError(res.message)
    w=[Q(float(x)).limit_denominator(100000) for x in res.x]
    assert all(sum(k*w[i] for i,k in r.items())<=b for r,b in zip(rows,rhs))
    dual={j:Q(float(-x)).limit_denominator(100000) for j,x in enumerate(res.ineqlin.marginals) if abs(x)>1e-8}
    lhs=Counter()
    for j,q in dual.items():
        assert q>=0
        for i,k in rows[j].items():lhs[i]+=k*q
    assert all(lhs[i]==co[i] for i in range(n))
    z=sum(q*rhs[j] for j,q in dual.items())
    assert z==sum(w[i]*k for i,k in obj.items())
    return z,len(dual),w
objective={vid[s]:1 if expected[s]==0 else -1 for s in var}
const=sum(expected.values())
mx,dc,w=optimum(objective)
print('exceptional strip LP rows, variables, exact max L1 distance from 3F+vY_B, dual support:',
      len(rows),n,mx+const,dc,flush=True)
if mx+const:
    print('one rational feasible differing profile, v=',w[vi],
          [(name(s),str(w[vid[s]])) for s in var if w[vid[s]]!=expected[s]],flush=True)
    varying=[]
    for s in var:
        j=vid[s];sg=objective[j];z,_,_=optimum({j:sg})
        if z!=sg*expected[s]:varying.append((name(s),expected[s],str(sg*z)))
    print('coordinates not forced to the predicted value:',varying,flush=True)

def numeric(u,v):
    a=2*u+v;b={l:u*fheight(l)+v*yheight(l) for l in L}
    c={h:u*fheight(h)+v*yheight(h) for h in H}
    V=a**3-sum(x**3 for x in c.values())
    P=(a-1)*(a-2)*(a-3)//6-sum(comb(x,3) for x in c.values())
    for s,x in b.items():
        k=len(inc[s])-1;d=a+k*x-sum(c[h] for h in inc[s])
        V+=k*x**3-3*d*x*x
        P+=(1-d)*comb(x,2)+k*comb(x,3)
    return V,P
print('boundary family 3F+vY_B, v=0,1,2,3,4:',[numeric(3,v) for v in range(5)],flush=True)
```
