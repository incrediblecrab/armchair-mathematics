```python
from itertools import combinations, permutations, product
from collections import Counter
from math import comb
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
E=255
def sub(x,y):return x&y==x
def mask(s):return sum(1<<(i-1) for i in s)
def lab(x):return ''.join(str(i+1) for i in range(8) if x>>i&1)
lines={mask((i,j,i^j)) for i,j in combinations(range(1,8),2)}
def rk(x):return x.bit_count()+min(3,(E^x).bit_count())-int((E^x) in lines)-3
cl=[x|sum(1<<i for i in range(8) if not x>>i&1 and rk(x|1<<i)==rk(x)) for x in range(256)]
F=[x for x in range(256) if cl[x]==x]
R=[r for r in F if rk(r)==3]; H=[h for h in F if rk(h)==4]
star={r:[h for h in H if sub(r,h)] for r in R}
group=[]
for u,v,w in permutations(range(1,8),3):
 if u^v==w:continue
 f=(0,u,v,u^v,w,u^w,v^w,u^v^w,8)
 group.append([mask(f[i+1] for i in range(8) if x>>i&1) for x in range(256)])
def reps(seq):
 todo=set(seq);ans=[]
 while todo:
  s=min(todo);ans.append(s)
  todo-={tuple(sorted((g[r],t) for r,t in s)) for g in group}
 return ans
def C(n,k):return comb(n,k) if n>=k else 0
# Project the joint inequalities to the selectors x_H=[b_H=4].
# Projected UNSAT suffices even without using the V row.
var={h:i+1 for i,h in enumerate(H)}
def cuts(a,s):
 heights=dict(s)
 base={h:max([0]+[t for r,t in s if sub(r,h)]) for h in H}
 clauses=set()
 def forbid(J):clauses.add(tuple(sorted(-var[h] for h in J)))
 for h in H:
  if base[h]==4:clauses.add((var[h],))
 for A in F:
  if rk(A)>3:continue
  cap=heights.get(A,2 if rk(A)==3 else 0)
  hs=[h for h in H if sub(A,h)]
  demands=[(r,t) for r,t in s if A!=r and sub(A,r)]
  # Exhaust disjoint packings with each hyperplane at its guaranteed base
  # or at its selected height 4. Larger anchor heights weaken this cut.
  items=[(x^A,t-cap,0) for x,t in demands if t>cap]
  items += [(h^A,base[h]-cap,0) for h in hs if base[h]>cap]
  items += [(h^A,4-cap,h) for h in hs if base[h]<4 and cap<4]
  def rec(i,used,total,hy):
   for j in range(i,len(items)):
    D,d,h=items[j]
    if used&D:continue
    nh=hy+(h,) if h else hy
    if total+d>a-cap:forbid(nh)
    else:rec(j+1,used|D,total+d,nh)
  rec(0,0,0,())
 # Require Q<0. With h=4 the mixed line terms cancel exactly
 # the point costs for every hyperplane containing a height-three r.
 uncharged={h for r,t in s if t==3 for h in star[r]}
 k=C(a-1,4)+1+sum((1-a+t)*C(t,3)+(len(star[r])-1)*C(t,4) for r,t in s)
 lits=[var[h] for h in H if h not in uncharged]
 if k>len(lits):return None
 card=CardEnc.atleast(lits,bound=max(0,k),top_id=len(H),encoding=EncType.totalizer)
 return list(clauses)+card.clauses
for a in (7,8):
 seq=[((r,t),) for r in R for t in (3,4)]
 seq += [((r,t),(s,u)) for r,s in combinations(R,2) if cl[r|s]==E
         for t,u in product((3,4),repeat=2) if t+u<=a]
 cases=reps(seq);stats=Counter();examples={};start=monotonic()
 for s in cases:
  cc=cuts(a,s)
  if cc is None: sat=False
  else:
   with Solver(name='g4',bootstrap_with=cc) as sol:
    sat=sol.solve()
    if sat:
     positive=set(sol.get_model())
     key=tuple(sorted(t for r,t in s))
     examples.setdefault(key,(tuple((lab(r),t) for r,t in s),[lab(h) for h in H if var[h] in positive]))
  stats[tuple(sorted(t for r,t in s)),sat]+=1
 print("a,h",a,4,"orbit counts",dict(stats),"first residuals",examples,"sec",round(monotonic()-start,2),flush=True)
```
