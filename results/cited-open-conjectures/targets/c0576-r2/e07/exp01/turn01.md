```python
from itertools import combinations, permutations
from collections import Counter
E = 255
bit = lambda i: 1 << (i-1)
def mask(xs): return sum(bit(i) for i in xs)
def labels(s): return tuple(i for i in range(1,9) if s & bit(i))
def sub(s,t): return s & ~t == 0
lines = {mask((i,j,i^j)) for i,j in combinations(range(1,8),2)}
def primal(s):
    n=s.bit_count()
    return n if n<=2 else 2 if s in lines else 3
rk=[s.bit_count()+primal(E^s)-3 for s in range(256)]
cl=[s | sum(bit(i) for i in range(1,9) if not s&bit(i) and rk[s|bit(i)]==rk[s]) for s in range(256)]
F=[s for s in range(256) if cl[s]==s]
R=[s for s in F if rk[s]==3]
H=[s for s in F if rk[s]==4]
group=[]
for u,v,w in permutations(range(1,8),3):
    if w==u^v: continue
    f=[0,u,v,u^v,w,u^w,v^w,u^v^w,8]
    group.append(tuple(mask(f[i] for i in labels(s)) for s in range(256)))
def orbits(seq):
    todo={tuple(sorted(s)) for s in seq}; ans=[]
    while todo:
        key=min(todo)
        orb={tuple(sorted(g[x] for x in key)) for g in group}
        ans.append((key,len(orb))); todo-=orb
    return ans
print("flats",Counter((rk[s],s.bit_count()) for s in F))
print("intervals",sum(sub(s,t) and s!=t for s in F for t in F))
for name,seq in [('containing H',[(h,) for h in H]),('one heavy',[(r,) for r in R]),('spanning pair',[(r,s) for r,s in combinations(R,2) if cl[r|s]==E])]:
    print(name,[(tuple(labels(x) for x in key),n) for key,n in orbits(seq)])
for (h,),n in orbits([(h,) for h in H]):
    print("H",labels(h),"internal rank-three flats",[(labels(r),sum(sub(r,k) for k in H)) for r in R if sub(r,h)])
```
