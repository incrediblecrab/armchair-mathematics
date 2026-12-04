```python
from pathlib import Path
import tempfile
p = Path(tempfile.mkdtemp(prefix="fano_kv_", dir="."))
(p/"model.py").write_text(r'''
from itertools import combinations, permutations
from collections import Counter
from math import comb
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix
E=255
def lab(x): return tuple(i+1 for i in range(8) if x>>i&1)
def mask(s): return sum(1<<(i-1) for i in s)
def sub(x,y): return x&~y==0
lines={mask((i,j,i^j)) for i,j in combinations(range(1,8),2)}
def primal(x): return min(3,x.bit_count())-(x in lines)
rk=[x.bit_count()+primal(E^x)-3 for x in range(256)]
cl=[x|sum(1<<i for i in range(8) if not x>>i&1 and rk[x|1<<i]==rk[x]) for x in range(256)]
F=[x for x in range(256) if cl[x]==x]
R=[x for x in F if rk[x]==3]; H=[x for x in F if rk[x]==4]
inc={r:[h for h in H if sub(r,h)] for r in R}
I=[]
for A in F:
 for B in F:
  if A==B or not sub(A,B): continue
  mid=[x for x in F if x not in (A,B) and sub(A,x) and sub(x,B)]
  atoms=[x for x in mid if rk[x]==rk[A]+1] or [B]
  I.append((A,B,mid,atoms))
P=[(x,y,x&y,cl[x|y]) for x,y in combinations(F,2) if not sub(x,y) and not sub(y,x)]
group=[]
for u,v,w in permutations(range(1,8),3):
 if w==u^v: continue
 f=(0,u,v,u^v,w,u^w,v^w,u^v^w,8)
 group.append(tuple(mask(f[i] for i in lab(x)) for x in range(256)))
def reps(seq):
 todo={tuple(sorted(s)) for s in seq}; ans=[]
 while todo:
  k=min(todo); ans.append(k); todo-={tuple(sorted(g[x] for x in k)) for g in group}
 return ans
sing=reps([(r,) for r in R])
span=reps([(r,s) for r,s in combinations(R,2) if cl[r|s]==E])
containers=[v[0] for v in reps([(h,) for h in H])]
def C(n,k):
 if n<0: return (-1)**k*comb(k-n-1,k)
 return comb(n,k) if n>=k else 0
class X(dict):
 def __add__(s,t):
  if isinstance(t,int): t={-1:t}
  q=X(s)
  for k,v in t.items(): q[k]=q.get(k,0)+v
  return q
 __radd__=__add__
 def __mul__(s,n): return X({k:n*v for k,v in s.items()})
 __rmul__=__mul__
 def __neg__(s): return s*-1
 def __sub__(s,t): return s+(-t)
 def __rsub__(s,t): return -s+t
def const(k): return X({-1:k})
class Model:
 def __init__(m): m.lo=[];m.hi=[];m.it=[];m.rows=[];m.rl=[];m.ru=[]
 def var(m,l,u,i=0):
  j=len(m.it);m.lo.append(l);m.hi.append(u);m.it.append(i);return X({j:1})
 def row(m,e,l=-np.inf,u=np.inf):
  t=e.get(-1,0);d={k:v for k,v in e.items() if k>=0 and v}
  if not d:
   if not l<=t<=u: raise Impossible
   return
  m.rows.append(d);m.rl.append(l-t);m.ru.append(u-t)
 def solve(m,sec):
  i=[];j=[];v=[]
  for t,row in enumerate(m.rows):
   for k,x in row.items(): i.append(t);j.append(k);v.append(x)
  A=coo_matrix((v,(i,j)),shape=(len(m.rows),len(m.it))).tocsc()
  sol=milp(np.zeros(len(m.it)), integrality=m.it,bounds=Bounds(m.lo,m.hi),
   constraints=LinearConstraint(A,m.rl,m.ru),options={'time_limit':sec,'mip_rel_gap':0})
  return sol
class Impossible(Exception): pass
def model(a,allowed,required=(),fix=None,hmax=None,allintervals=True):
 # allowed: flats at which c can exceed 2. required: such flats forced heavy.
 fix=fix or {}; hmax=a if hmax is None else hmax
 lo={x:0 for x in F}
 hi={x:0 if rk[x]<3 else min(hmax,2) if x in R and x not in allowed else hmax for x in F}
 lo[E]=hi[E]=a
 for r in required: lo[r]=3
 for x,t in fix.items(): lo[x]=max(lo[x],t);hi[x]=min(hi[x],t)
 while True:
  before=sum(hi.values())-sum(lo.values())
  if any(lo[x]>hi[x] for x in F): raise Impossible
  for x,y,i,j in P:
   lo[j]=max(lo[j],lo[x]+lo[y]-hi[i]); lo[i]=max(lo[i],lo[x]+lo[y]-hi[j])
   hi[x]=min(hi[x],hi[i]+hi[j]-lo[y]); hi[y]=min(hi[y],hi[i]+hi[j]-lo[x])
  for A,B,mid,atoms in I:
   hi[A]=min(hi[A],hi[B]);lo[B]=max(lo[B],lo[A])
   if len(atoms)>1:
    tot=sum(lo[x] for x in atoms)
    lo[B]=max(lo[B],tot-(len(atoms)-1)*hi[A])
    for x in atoms: hi[x]=min(hi[x],hi[B]+(len(atoms)-1)*hi[A]-tot+lo[x])
  if sum(hi.values())-sum(lo.values())==before: break
 m=Model();z={};sel={}
 for x in F:
  if hi[x]==lo[x]:
   z[x]=const(lo[x]);sel[x]={lo[x]:const(1)}
  else:
   v=m.var(lo[x],hi[x]);z[x]=v
   ts=range(lo[x],hi[x]+1);s={t:m.var(0,1,1) for t in ts};sel[x]=s
   m.row(sum(s.values()),1,1);m.row(v-sum(t*s[t] for t in ts),0,0)
 def fn(x,f): return sum((f(t)*v for t,v in sel[x].items()),const(0))
 V=const(a**4);Q=const(C(a-1,4))
 for h in H:
  V-=fn(h,lambda b:b**4);Q-=fn(h,lambda b:C(b,4))
 for r in R:
  k=len(inc[r]);T=a+(k-1)*z[r]-sum(z[h] for h in inc[r])
  if hi[r]==0:
   m.row(T,0);continue
  if len(sel[r])==1:
   w={lo[r]:T};m.row(T,0,a-lo[r])
  else:
   w={t:m.var(0,a-t) for t in sel[r]}
   m.row(sum(w.values())-T,0,0)
   for t,y in w.items(): m.row(y-(a-t)*sel[r][t],u=0)
  V+=fn(r,lambda t:(k-1)*t**4)-sum(4*t**3*y for t,y in w.items())
  Q+=fn(r,lambda t:C(t,3)+(k-1)*C(t,4))-sum(C(t,3)*y for t,y in w.items())
 m.row(V,1);m.row(Q,u=-1)
 if allintervals:
  for A,B,mid,atoms in I:
   if not mid: continue # monotone cover, place the whole difference on one atom
   if all(hi[x]<=lo[A] for x in mid): continue
   if len(mid)==len(atoms):
    m.row(z[B]+(len(atoms)-1)*z[A]-sum(z[x] for x in atoms),0);continue
   w=[m.var(0,a) for x in atoms]
   m.row(sum(w)+z[A]-z[B],0,0)
   for x in mid:
    if hi[x]<=lo[A]: continue
    m.row(sum(v for v,y in zip(w,atoms) if sub(y,x))+z[A]-z[x],0)
 m.z=z;m.V=V;m.Q=Q
 return m
''')
import sys,time
sys.path.insert(0,str(p))
from model import *
print("directory",p,flush=True)
for a,rs,c in [(5,sing[0],3),(6,sing[0],3),(8,span[0],4)]:
 start=time.monotonic()
 try:
  m=model(a,rs,rs,{rs[0]:c},a-2)
  sol=m.solve(22)
  print(a,[lab(r) for r in rs],c,"rows/vars",len(m.rows),len(m.it),sol.message,round(time.monotonic()-start,2),flush=True)
 except Impossible:
  print(a,[lab(r) for r in rs],c,"exact presolve infeasible",flush=True)
```
