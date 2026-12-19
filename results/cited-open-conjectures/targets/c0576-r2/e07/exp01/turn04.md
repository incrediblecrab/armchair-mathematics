```python
from itertools import combinations, permutations
from collections import Counter
from math import comb
from time import monotonic
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix

E=255
def sub(x,y): return (x&y)==x
def lab(x): return ''.join(str(i+1) for i in range(8) if x>>i&1)
def mask(xs): return sum(1<<(i-1) for i in xs)
flines={mask((i,j,i^j)) for i,j in combinations(range(1,8),2)}
def rk(x): return x.bit_count()+min(3,(E^x).bit_count())-((E^x) in flines)-3
cl=[x|sum(1<<i for i in range(8) if not (x>>i&1) and rk(x|1<<i)==rk(x)) for x in range(256)]
F=[x for x in range(256) if cl[x]==x]
R=[r for r in F if rk(r)==3]; H=[h for h in F if rk(h)==4]
inc={r:[h for h in H if sub(r,h)] for r in R}
I=[]
for A,B in combinations(F,2):
 if sub(A,B):
  mid=[x for x in F if A<x<B and sub(A,x) and sub(x,B)]
  atoms=[x for x in mid if rk(x)==rk(A)+1]
  I.append((A,B,mid,atoms))
P=[(x,y,x&y,cl[x|y]) for x,y in combinations(R+H,2) if not sub(x,y) and not sub(y,x)]
group=[]
for u,v,w in permutations(range(1,8),3):
 if u^v==w: continue
 f=(0,u,v,u^v,w,u^w,v^w,u^v^w,8)
 group.append([mask(f[i+1] for i in range(8) if x>>i&1) for x in range(256)])
def reps(seq):
 todo={tuple(sorted(s)) for s in seq}; ans=[]
 while todo:
  s=min(todo);ans.append(s)
  todo-={tuple(sorted(g[x] for x in s)) for g in group}
 return ans
branches=[('S',s,s) for s in reps([(r,) for r in R])]
for s in reps(combinations(R,2)):
 h=cl[s[0]|s[1]]
 branches.append(('P' if h==E else 'C',s,s if h==E else tuple(r for r in R if sub(r,h))))
def C(n,k): return comb(n,k) if n>=k else 0
class X(dict):
 def __add__(s,t):
  if isinstance(t,int): t={-1:t}
  q=X(s)
  for k,v in t.items():q[k]=q.get(k,0)+v
  return q
 __radd__=__add__
 def __mul__(s,n):return X({k:v*n for k,v in s.items()})
 __rmul__=__mul__
 def __neg__(s):return s*-1
 def __sub__(s,t):return s+(-t)
 def __rsub__(s,t):return -s+t
def con(n):return X({-1:n})
class Empty(Exception): pass
def run(a,s,al,sec):
 L={x:3 if x in s else 0 for x in F}
 U={x:0 if rk(x)<3 else 2 if x in R and x not in al else a-2 for x in F}
 L[E]=U[E]=a
 while True:
  d=sum(U.values())-sum(L.values())
  if any(L[x]>U[x] for x in F):raise Empty
  for x,y,i,j in P:
   L[j]=max(L[j],L[x]+L[y]-U[i]);L[i]=max(L[i],L[x]+L[y]-U[j])
   U[x]=min(U[x],U[j]+U[i]-L[y]);U[y]=min(U[y],U[j]+U[i]-L[x])
  for A,B,mid,atoms in I:
   L[B]=max(L[B],L[A]);U[A]=min(U[A],U[B])
   if atoms:
    tot=sum(L[x] for x in atoms); cap=U[B]+(len(atoms)-1)*U[A]
    L[B]=max(L[B],tot-(len(atoms)-1)*U[A])
    for x in atoms:U[x]=min(U[x],cap-tot+L[x])
  if d==sum(U.values())-sum(L.values()):break
 lo=[];hi=[];it=[];ii=[];jj=[];vv=[];rl=[];ru=[]
 def var(l,u,b=False):
  j=len(lo);lo.append(l);hi.append(u);it.append(int(b));return X({j:1})
 def row(e,l=-np.inf,u=np.inf):
  t=e.get(-1,0); ent=[(k,v) for k,v in e.items() if k>=0 and v]
  if not ent:
   if not l<=t<=u:raise Empty
   return
  i=len(rl);rl.append(l-t);ru.append(u-t)
  for k,v in ent:ii.append(i);jj.append(k);vv.append(v)
 z={};sel={}
 for x in F:
  if U[x]==L[x]:
   z[x]=con(L[x]);sel[x]={L[x]:con(1)}
  else:
   if x in R and U[x]<=2:
    z[x]=var(L[x],U[x],True)
    sel[x]=None
   else:
    sel[x]={t:var(0,1,True) for t in range(L[x],U[x]+1)}
    row(sum(sel[x].values()),1,1);z[x]=sum(t*v for t,v in sel[x].items())
 def fun(x,f):return sum((f(t)*v for t,v in sel[x].items()),con(0))
 Q=con(C(a-1,4));V=con(a**4)
 for h in H:Q-=fun(h,lambda b:C(b,4));V-=fun(h,lambda b:b**4)
 for r in R:
  k=len(inc[r]);T=a+(k-1)*z[r]-sum(z[h] for h in inc[r])
  if sel[r] is None:
   sel[r]={t:var(0,1,True) for t in range(L[r],U[r]+1)}
   row(sum(sel[r].values()),1,1);row(z[r]-sum(t*v for t,v in sel[r].items()),0,0)
  if L[r]==U[r]:w={L[r]:T};row(T,0,a-L[r])
  else:
   w={t:var(0,a-t) for t in sel[r]}
   row(sum(w.values())-T,0,0)
   for t,y in w.items():row(y-(a-t)*sel[r][t],u=0)
  V+=fun(r,lambda t:(k-1)*t**4)-sum(4*t**3*y for t,y in w.items())
  Q+=fun(r,lambda t:C(t,3)+(k-1)*C(t,4))-sum(C(t,3)*y for t,y in w.items())
 row(V,1);row(Q,u=-1)
 for x,y,i,j in P:row(z[j]+z[i]-z[x]-z[y],0)
 for A,B,mid,atoms in I:
  if not mid:row(z[B]-z[A],0);continue
  if len(mid)==len(atoms):row(z[B]+(len(atoms)-1)*z[A]-sum(z[x] for x in atoms),0);continue
  if all(U[x]<=L[A] for x in mid):continue
  w={x:var(0,a) for x in atoms}
  row(sum(w.values())+z[A]-z[B],0,0)
  for x in mid:
   if U[x]>L[A]:row(sum(y for j,y in w.items() if sub(j,x))+z[A]-z[x],0)
 mat=coo_matrix((vv,(ii,jj)),shape=(len(rl),len(it))).tocsc()
 sol=milp(np.zeros(len(it)),integrality=it,bounds=Bounds(lo,hi),constraints=LinearConstraint(mat,rl,ru),options={'time_limit':sec,'mip_rel_gap':0})
 if sol.x is not None:
  def val(e):return round(sum(v*(1 if k==-1 else sol.x[k]) for k,v in e.items()))
  print("PROFILE",a,val(V),val(Q),[(lab(x),val(z[x])) for x in R+H if val(z[x])],flush=True)
 return sol.status
print("branch counts",Counter(t for t,s,al in branches),flush=True)
start=monotonic()
for a in (8,7,6,5):
 counts=Counter()
 for t,s,al in branches:
  if monotonic()-start>267:break
  try: result=run(a,s,al,3)
  except Empty:result='exact presolve'
  counts[t,str(result)]+=1
  if a==8 or result in (0,1):print(a,t,tuple(map(lab,s)),result,flush=True)
 print("summary",a,counts,round(monotonic()-start,1),flush=True)
```


