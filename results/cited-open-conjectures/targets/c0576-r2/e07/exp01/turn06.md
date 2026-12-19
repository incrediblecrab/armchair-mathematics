```python
from itertools import combinations, permutations
from collections import Counter
from math import comb
from time import monotonic

E=255
def sub(x,y): return x&y==x
def mask(s): return sum(1<<(i-1) for i in s)
def lab(x): return ''.join(str(i+1) for i in range(8) if x>>i&1)
lines={mask((i,j,i^j)) for i,j in combinations(range(1,8),2)}
def rk(x): return x.bit_count()+min(3,(E^x).bit_count())-int((E^x) in lines)-3
cl=[x|sum(1<<i for i in range(8) if not x>>i&1 and rk(x|1<<i)==rk(x)) for x in range(256)]
F=[x for x in range(256) if cl[x]==x]
R=[r for r in F if rk(r)==3]; H=[h for h in F if rk(h)==4]
group=[]
for u,v,w in permutations(range(1,8),3):
 if u^v==w: continue
 f=(0,u,v,u^v,w,u^w,v^w,u^v^w,8)
 group.append([mask(f[i+1] for i in range(8) if x>>i&1) for x in range(256)])
Ts={min(g[t] for g in group) for t in H}
def C(n,k):return comb(n,k) if n>=k else 0

# Gap two: exterior c<=2. The exact negative-Q condition is
# sum_{r in T}(binom(c,3)+delta*binom(c,2)) > binom(h,3).
# Ignore non-scoring heights: this only weakens our necessary cuts.
for h in (4,5,6):
 for T in sorted(Ts):
  a=h+2
  rs=[r for r in R if sub(r,T)]; n=len(rs)
  ext=[[K for K in H if K!=T and sub(r,K)] for r in rs]
  pairs=[p for p in F if rk(p)==2 and sub(p,T)]
  through=[[j for j,p in enumerate(pairs) if sub(p,r)] for r in rs]
  stab=[g for g in group if g[T]==T]
  perms=[tuple(rs.index(g[r]) for r in rs) for g in stab]
  target=C(h,3)+1
  seen=set();counts=Counter();examples=[]
  def score(t):return C(t,3)+(C(t,2) if t+2<=h else 0)
  def inspect(c):
   key=min(tuple(c[j] for j in p) for p in perms)
   if key in seen:return
   seen.add(key);counts['local orbits']+=1
   base=sum(C(t,3) for t in c)
   opt=[i for i,t in enumerate(c) if 2<=t<=h-2]
   b={T:h}
   for i in range(n):
    for K in ext[i]:b[K]=c[i]
   # upper bound at an intersection of two distinct hyperplanes.
   # The r internal to T have their actual heights, except dormant
   # (non-scoring) r recorded as zero, which can actually be 1 or 2.
   # Exterior rank-three heights are bounded by a-h=2.
   cu={r:(c[i] if c[i] else 2) for i,r in enumerate(rs)}
   def pair_ok(K):
    for J,t in b.items():
     if J==K or b[K]+t<=a:continue
     meet=J&K
     if b[K]+t>a+(cu.get(meet,2) if rk(meet)==3 else 0):return False
    return True
   if not all(pair_ok(K) for K in b):return
   def emit():
    counts['lift patterns after pair cuts']+=1
    # Lower heights known for every positive scoring flat and every
    # hyperplane through it. Upper heights elsewhere allow all repairs.
    zl={T:h,E:a}; zl.update(b);zl.update(zip(rs,c))
    def upper(A):
     if A==E:return a
     if rk(A)<3:return 0
     if rk(A)==3:return cu.get(A,2)
     return h
    # All exact disjoint-packing cuts on [A,E], using only positive
    # demand sets. Also pack on [A,T] for every A strictly below T.
    for B in (T,E):
     for A in F:
      if A==B or not sub(A,B) or rk(B)-rk(A)<2:continue
      ua=upper(A)
      items=[(x^A,t-ua) for x,t in zl.items()
             if x not in (A,B) and sub(A,x) and sub(x,B) and t>ua]
      best={0:0}
      for D,v in items:
       for S,w in list(best.items()):
        if not (S&D):
         if w+v>zl[B]-ua:return
         best[S|D]=max(best.get(S|D,0),w+v)
    counts['after interval packings']+=1
    if len(examples)<2:
     examples.append(([(lab(r),t) for r,t in zip(rs,c) if t],
                      [(lab(K),v) for K,v in b.items() if K!=T and v>=4]))
   def lift(j,s):
    if s+sum(C(c[i],2) for i in opt[j:])<target:return
    if j==len(opt):emit();return
    i=opt[j]
    # A recorded 2 is a scoring height only if it receives the lift.
    if c[i]!=2:lift(j+1,s)
    for K in ext[i]:
     b[K]+=2
     if pair_ok(K):lift(j+1,s+C(c[i],2))
     b[K]-=2
   lift(0,base)
  def rec(c,used,mx,s):
   i=len(c)
   cap=[min([h-mx]+[h-used[j] for j in through[l]]) for l in range(i,n)]
   if s+sum(max(score(t) for t in range(m+1)) for m in cap)<target:return
   if i==n:
    if mx>=3:inspect(c)
    return
   for t in [0]+list(range(2,cap[0]+1)):
    for j in through[i]:used[j]+=t
    rec(c+[t],used,max(mx,t),s+score(t))
    for j in through[i]:used[j]-=t
  start=monotonic()
  rec([],[0]*len(pairs),0,0)
  print("a,h,T",a,h,lab(T),dict(counts),"examples",examples,
        "sec",round(monotonic()-start,2),flush=True)
```
