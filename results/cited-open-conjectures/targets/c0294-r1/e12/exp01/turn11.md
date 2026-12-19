```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from math import comb

# Try to certify the full Hall-optimal threshold 75, not just 57.
W = (0,0,3,6,14,22,30,38,75)
@lru_cache(None)
def eq(n,s):
    if not n:
        return 0 if s==0 else 10**6
    q,r=divmod(abs(s),n)
    return 10**6 if q>8 or (q==8 and r) else (n-r)*W[q]+(r*W[q+1] if r else 0)

def cross(a):
    t=sum(a)
    return t*(20-t)-sum(v*(4-v) for v in a)

# At either end of the weak ordering, at most THREE exception colors
# can carry backward arcs, even when the opposite side has many cycles.
# For one backward arc per active color choose u=pred(head), v=succ(tail);
# they have that color. Across distinct colors, one of u_i <- v_j or
# u_j <- v_i must exist: otherwise the two crossed forward arcs splice
# two factor cycles into one, or three into two. Hence writing
# p_i=color(pred(u_i)), q_i=color(succ(v_i)), every i!=j satisfies
# p_i=q_j or p_j=q_i. The vertices counted by all p's and q's are distinct.
# Independently enumerate the possible multiset of (p,q) labels:
# adding a duplicate is allowed, but consumes additional color capacity.
states=[(p,q) for p in range(5) for q in range(5)]
def compatible(a,b):
    return a[0]==b[1] or a[1]==b[0]
@lru_cache(None)
def offers(prefix):
    counts=Counter(x for pair in prefix for x in pair)
    ans=len(prefix)
    for pair in states:
        if prefix and pair<prefix[-1]: continue
        if not all(compatible(pair,old) for old in prefix): continue
        if any(counts[x]+pair.count(x)>4 for x in set(pair)): continue
        ans=max(ans,offers(prefix+(pair,)))
    return ans
activecap=offers(())
assert activecap==3
print("exact maximum number of active exception colors",activecap,flush=True)

@lru_cache(None)
def profiles(t):
    return tuple(a for a in combinations_with_replacement(range(5),5)
                 if sum(a)==t and 2*max(a)<=t)
def backcap(a):
    return sum(sorted((v*(4-v) for v in a),reverse=True)[:activecap])
@lru_cache(None)
def endlo(t):
    return min((cross(a)+1)//2-backcap(a) for a in profiles(t))
@lru_cache(None)
def joint(t,u):
    return min(eq(t,s)+eq(u,v)+eq(20-t-u,-s-v)
               for s in range(endlo(t),8*t+1)
               for v in range(-8*u,-endlo(u)+1))
def lens(n):
    if not n: yield ()
    for k in range(3,n+1):
        for p in lens(n-k): yield (k,)+p
L=[p for p in lens(20) if len(p)>=3]
cnt=Counter(joint(p[0],p[-1]) for p in L)
print(">=3 cycles",len(L),"joint minimum",min(cnt),"multiplicity",cnt[min(cnt)],
      "below 75",sum(v for k,v in cnt.items() if k<75),flush=True)

@lru_cache(None)
def maxcheap(t):
    return max(s for s in range(8*t+1) if eq(t,s)+eq(20-t,-s)<75)
def need(a):
    return (cross(a)+1)//2-maxcheap(sum(a))
def canonical(word):
    def relabel(w):
        m={}
        return tuple(m.setdefault(c,len(m)) for c in w)
    return min(relabel(word[k:]+word[:k]) for k in range(len(word)))
def words(t):
    def rec(w):
        if len(w)==t:
            if w[-1]!=w[0] and canonical(w)==w:
                a=tuple(w.count(k) for k in range(5))
                if backcap(a)>=need(a): yield w
            return
        for c in range(min(4,max(w)+1)+1):
            if c!=w[-1] and w.count(c)<4: yield from rec(w+(c,))
    yield from rec((0,))
todo=[]
for t in range(3,11):
    ps=[a for a in profiles(t) if backcap(a)>=need(a)]
    if not ps: continue
    ws=list(words(t)); todo.extend(ws)
    print("two-cycle survivors",t,[(a,need(a),backcap(a)) for a in ps],ws,flush=True)

# Exact two-cycle relaxation WITHOUT SAT or long-cycle word enumeration.
# Enumerate the incidences L[v] for outside vertices v of color c:
# u in L[v] means pred_B(v) -> succ_A(u), where u also has color c.
# Vertices inside each outside color are exchangeable at this stage.
# Once the incidence multiset is fixed, only the successor of v determines
# ALL the backward arcs whose tail is v. Test necessary conditions for
# these successors to form ONE cycle. No untested choice is symmetry-pruned.
def incs(w):
    t=len(w); a=tuple(w.count(k) for k in range(5)); req=need(a)
    groups=[]
    for c in range(5):
        allowed=sum(1<<u for u in range(t) if w[u]==c)
        subs=tuple(m for m in range(1<<t) if not m&~allowed)
        groups.append(tuple(combinations_with_replacement(subs,4-a[c])))
    for rows in product(*groups):
        if sum(any(r) for r in rows)>activecap: continue
        if sum(z.bit_count() for r in rows for z in r)<req: continue
        yield [(c,m) for c,r in enumerate(rows) for m in r]

def feasible(w,vertices):
    t=len(w); n=len(vertices); full=(1<<t)-1
    def succ(m): return ((m<<1)&full)|(m>>(t-1))
    # A successor TYPE is sufficient for all four-switch and capacity
    # constraints. Deliberately relax its individual identity.
    types=sorted(set(vertices))
    pool=[vertices.count(q) for q in types]
    colors=[c for c,m in vertices]
    L=[m for c,m in vertices]
    heads=[succ(m) for c,m in types]
    colorbits=[sum(1<<u for u in range(t) if w[u]==c) for c in range(5)]
    active=[j for j in range(n) if L[j]]
    D={j:tuple(k for k,(d,m) in enumerate(types)
               if colors[j]!=d and not(heads[k]&colorbits[colors[j]]))
       for j in active}
    # For differently colored active columns j,h ALL pairs of incidences
    # must avoid the four-switch. The disjunction for their Cartesian
    # product is equivalent to one of two entire subset inclusions.
    def ok(j,k,h,b):
        return (colors[j]==colors[h] or L[j]&~heads[b]==0 or L[h]&~heads[k]==0)
    def search(rem,chosen,escaped):
        if not rem:
            # At least one edge must leave every proper nonempty set on
            # a Hamilton cycle. Apply this to every union of active types.
            active_types=sorted({vertices[j] for j in active})
            for mask in range(1,1<<len(active_types)):
                U={q for i,q in enumerate(active_types) if mask>>i&1}
                if sum(vertices.count(q) for q in U)==n: continue
                if all(types[k] in U for j,k in chosen if vertices[j] in U):
                    return None
            return tuple(chosen)
        opts={j:[k for k in D[j] if pool[k] and
                 all(ok(j,k,h,b) for h,b in chosen)] for j in rem}
        j=min(rem,key=lambda z:(len(opts[z]),z))
        for k in opts[j]:
            pool[k]-=1
            r=search(rem-{j},chosen+[(j,k)],escaped or not types[k][1])
            pool[k]+=1
            if r is not None: return r
        return None
    return search(set(active),[],False)

unresolved=[]
for w in todo:
    count=good=0; ex=None
    for v in incs(w):
        count+=1
        q=feasible(w,v)
        if q is not None:
            good+=1
            if ex is None: ex=(tuple(v),q)
    print("word",w,"incidence multisets",count,"surviving",good,"first",ex,flush=True)
    if good: unresolved.append(w)
mu=Fraction(20*sum(comb(16,i)*W[abs(i-8)] for i in range(17)),65536)
print("unresolved two-cycle words",unresolved,"mean",str(mu),
      "fraction if threshold 75 certified",str(1-mu/75),flush=True)
```
