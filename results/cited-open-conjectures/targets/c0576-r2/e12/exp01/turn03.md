```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import importlib.util
from math import comb

E = 255
def sub(x,y): return x & y == x
def rf(s):
    v = {0}
    for i in range(1,8):
        if s & (1<<(i-1)): v |= {x^i for x in v}
    return min(3,len(v).bit_length()-1+bool(s&128))
rk = [s.bit_count()+rf(E^s)-3 for s in range(256)]
fl = [s for s in range(256) if all(rk[s|1<<i]>rk[s] for i in range(8) if not s>>i&1)]
P,L,R,H = [[s for s in fl if rk[s]==j] for j in range(1,5)]
inside = {(p,b):[g for g in fl if p!=g!=b and sub(p,g) and sub(g,b)]
          for p in fl for b in fl if p!=b and sub(p,b)}
@lru_cache(None)
def expand(t):
    if not t: return {():1}
    out=Counter()
    for flag,v in expand(t[:-1]).items():
        ch=(0,)+flag+(E,)
        p,b=next((p,b) for p,b in zip(ch,ch[1:]) if sub(t[-1],b))
        i=(t[-1]&~p)&-(t[-1]&~p)
        for g in inside[p,b]:
            if g&i and not sub(t[-1],g):
                out[tuple(sorted(flag+(g,),key=rk.__getitem__))]+=v
    return out
cuts=set()
for T in combinations(L,3):
    row=Counter()
    for flag,v in expand(T).items():
        ch=(0,)+flag+(E,)
        p,b=next((p,b) for p,b in zip(ch,ch[1:]) if rk[b]-rk[p]==2)
        row[b]+=v
        row[p]+=v*(len(inside[p,b])-1)
        for g in inside[p,b]: row[g]-=v
    row=tuple(sorted((f,w) for f,w in row.items() if w and rk[f]>=2))
    if row: cuts.add(row)
print("952-cut census",Counter(tuple(sorted((rk[f],w) for f,w in t)) for t in cuts))
print("solvers",[(s,importlib.util.find_spec(s) is not None)
      for s in ("z3","pysat","ortools","highspy","pyscipopt","swiglpk","cdd")])

# Exact projected Euler search for h<=3. Two distinct lines have join
# rank <=4 and meet of height zero; interval packing implies c_i+c_j<=h.
# Thus there is at most one Euler-active line (height >=2). Two heavy
# triples in a common hyperplane require height >=6-h on their meet.
# When h<=3 this forces a meet equal to the unique height-three line.
def B(t): return t*(t-1)//2
def lower_slice(h,c):
    vals=Counter()
    for l in (L if c>=2 else [0]):
        forced=set(r for r in R if l and sub(l,r) and c==3)
        opt=[r for r in R if r not in forced]
        # All nonforced height-three triples are pairwise spanning:
        # they cannot intersect in a height-three line.
        for n in range(3 if h>=3 else 1):
            for tt in combinations(opt,n):
                S=forced|set(tt)
                if any(rk[x|y]<5 and not (c==3 and x&y==l) for x,y in combinations(S,2)):
                    continue
                if any(all(rk[x|y]==5 for x,y in combinations(T,2)) for T in combinations(S,3)):
                    continue
                # Every H containing a heavy triple has height exactly 3.
                q=35-4*len(S)
                if c>=2:
                    rs=[r for r in R if sub(l,r)]
                    hs=[b for b in H if sub(l,b)]
                    for k in range(2,c+1):
                        z=lambda r:3 if r in S else c
                        n0=k-8+sum(z(r)-k for r in rs)
                        term=B(n0+2)
                        for b in hs:
                            shift=sum(z(r)-k for r in rs if sub(r,b))
                            allowed=[u for u in range(c,h+1)
                                     if u>=max(z(r) for r in rs if sub(r,b))
                                     and u>=c+sum(z(r)-c for r in rs if sub(r,b))]
                            assert allowed
                            # Allow independent H values, minimizing the
                            # binomial correction to obtain a rigorous bound.
                            term-=min(B(u-k-shift) for u in allowed)
                        q-=(k-1)*term
                vals[q]+=1
    return sorted(vals.items())
for h in (1,2,3):
    for c in range(1,h+1):
        print("h,max line,Q lower-bound histogram",h,c,lower_slice(h,c))
print("intervals needing witnesses by endpoint ranks",
      Counter((rk[p],rk[b]) for p,b in inside if rk[b]-rk[p]>=2))
for l in (3,129):
    print("line",l,"interval atom counts",
          Counter((rk[b],len([g for g in inside[l,b] if rk[g]==3])) for b in fl if l!=b and sub(l,b)))
```
