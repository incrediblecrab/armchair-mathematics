```python
from itertools import combinations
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
R=[r for r in F if rk(r)==3]; H=[K for K in F if rk(K)==4]
star={r:[K for K in H if sub(r,K)] for r in R}
def C(n,k):return comb(n,k) if n>=k else 0
# At (a,h)=(8,5) every exterior rank-three flat has c<=3.
# At most two exterior 3's; if T contains a 3 or 4, at most one.
# Each costs at most 4. Evaluate a relaxation of the full joint test:
# drop V>=1, retain the exact internal Q charges and these exterior bounds.
for T in map(mask,[(1,2,3,4),(1,2,3,8),(2,3,4,5,8)]):
 rs=[r for r in R if sub(r,T)]
 pairs=[p for p in F if rk(p)==2 and sub(p,T)]
 N=len(rs)
 for mc in (2,3,4):
  # mc=2 includes smaller internal maxima; mc=4 includes an actual 4.
  target=31-(8 if mc==2 else 4)
  options=[]
  for r in rs:
   opts=[(0,0,0,0)] # score, c lower bound, designated K, increment
   for c in range(1,mc+1):
    basic=2*C(c,3)
    if basic:opts.append((basic,c,0,0))
    for d in (2,3):
     bonus=C(d,2)*C(c,2)+C(d,3)*c
     if bonus and c+d<=5:
      opts.extend((basic+bonus,c,K,d) for K in star[r] if K!=T)
   options.append(sorted(opts,reverse=True))
  caps=[max(x[0] for x in row) for row in options]
  suffix=[sum(caps[i:]) for i in range(N+1)]
  through=[[j for j,p in enumerate(pairs) if sub(p,r)] for r in rs]
  cnt=Counter(); ex=[]; start=monotonic()
  def go(i,sc,cs,used,b):
   if sc+suffix[i]<target:return
   if i==N:
    if mc>2 and max(cs)!=mc:return
    cnt["score and pair cuts"]+=1
    # Lower heights forced by hyperplane-pair packing and by [r,E].
    # Upper heights used below need not be attained together.
    low=dict(zip(rs,cs))
    for r in R:
     k=len(star[r]); low[r]=max(low.get(r,0),(sum(b.get(K,0) for K in star[r])-8+k-2)//(k-1))
    for K,J in combinations(b,2):
     v=b[K]+b[J]-8
     if v>0:low[K&J]=max(low.get(K&J,0),v)
    if any(v>(mc if sub(r,T) else 3) for r,v in low.items()):return
    if sum(v>=3 for v in low.values())>2:return
    for J in H:
     inn=[r for r in R if sub(r,J) and low.get(r,0)>0]
     req=max([b.get(J,0)]+[low[r] for r in inn]+
             [low[r]+low[s] for r,s in combinations(inn,2)]+
             [sum(low[r] for r in inn if sub(p,r)) for p in F if rk(p)==2 and sub(p,J)])
     if req>5:return
     b[J]=req
    cnt['height propagation']+=1
    zl={**low,**b}
    for A in F:
     if rk(A)>3:continue
     ua=0 if rk(A)<3 else mc if sub(A,T) else 3
     its=[(x^A,v-ua) for x,v in zl.items() if x!=A and sub(A,x) and v>ua]
     best={0:0}
     for D,v in its:
      for S,t in list(best.items()):
       if S&D:continue
       if t+v>8-ua:return
       best[S|D]=max(best.get(S|D,0),t+v)
    cnt['interval packings']+=1
    if len(ex)<2:ex.append((sc,[(lab(r),c) for r,c in zip(rs,cs) if c],[(lab(K),v) for K,v in b.items() if v>=4]))
    return
   r=rs[i]
   for score,c,K,d in options[i]:
    if sc+score+suffix[i+1]<target:continue
    if c and ((cs and c+max(cs)>5) or any(used[j]+c>5 for j in through[i])):continue
    if c:
     bb=b.copy()
     for J in star[r]:
      if J!=T:bb[J]=c+(d if J==K else 0)
     if any(bb[J]+v>8 and rk(J&L)<3 for J in star[r] if J!=T for L,v in b.items() if L!=J):continue
    else:bb=b.copy()
    for j in through[i]:used[j]+=c
    go(i+1,sc+score,cs+[c],used,bb)
    for j in through[i]:used[j]-=c
  go(0,0,[],[0]*len(pairs),{T:5})
  print('a=8 h=5 T',lab(T),'internal max',mc,'target',target,dict(cnt),'examples',ex,'sec',round(monotonic()-start,2),flush=True)
```
