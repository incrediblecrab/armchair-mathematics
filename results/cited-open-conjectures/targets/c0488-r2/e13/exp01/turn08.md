```python
from math import comb
from functools import cache
from collections import Counter

def ci(*ds):
    h = (1,)
    for d in ds:
        h = tuple(sum(h[max(0,i-d+1):i+1]) for i in range(len(h)+d-1))
    return h

def at(p,i): return p[i] if 0 <= i < len(p) else 0
def ref(p,C): return tuple(n-at(p,len(C)-1-i) for i,n in enumerate(C))
def le(p,q): return all(x <= at(q,i) for i,x in enumerate(p))

@cache
def growth(i,n):
    if not n: return 0
    if not i: return 4
    a = 0
    for j in range(i,0,-1):
        if not n: break
        k = j
        while comb(k+1,j) <= n: k += 1
        n -= comb(k,j)
        a += comb(k+1,j+1)
    return a-int(i>=3)

@cache
def allowed(C,i,x,y):
    if not (0 <= x <= at(C,i) and 0 <= y <= at(C,i+1)): return False
    if not 0 <= i < len(C)-1: return True
    j = len(C)-2-i
    return y <= growth(i,x) and C[i]-x <= growth(j,C[i+1]-y)

def fits(p,C):
    return (all(0 <= n <= at(C,i) for i,n in enumerate(p)) and
            all(allowed(C,i,at(p,i),at(p,i+1)) for i in range(len(C)-1)))

def profiles(C,prefix=(),cap=None,target=None):
    def dfs(p):
        i = len(p)
        if i == len(C):
            if target is None or sum(p)==target: yield p
            return
        if target is not None and not sum(p)<=target<=sum(p)+sum(C[i:]): return
        for n in range(1+(min(C[i],cap[i]) if cap and i in cap else C[i])):
            if (i>=len(prefix) or n==prefix[i]) and allowed(C,i-1,at(p,i-1),n):
                yield from dfs(p+(n,))
    yield from dfs(())

E,C,L,D,U = ci(3,4,4,4),ci(2,3,4,4),ci(3,4,4),ci(2,2,4,4),ci(3,3,4,4)
caps = (48,32,20,17,16,16,16)
def tern(p): return sum(p) <= caps[6-p[2]]
T = frozenset(a for a in profiles(L) if tern(a) and tern(ref(a,L)))
S = {n:ci(*([4]*(4-n))) for n in range(5)}

def diff(p,a):
    return tuple(at(p,i+1)-at(a,i+1) for i in range(max(len(p),len(a))-1))

@cache
def side(p):
    e,n = p[1],10-p[2]
    if e<4 and not fits(p,L if e==3 else ci(*([4]*e))): return False
    if n>=2 and not fits(p,D):
        if n>4 or not any(a[0]==p[0] and fits(diff(p,a),S[n]) for a in T):
            return False
    if n>=4:
        pairs = [(a,diff(p,a)) for a in T if a[0]==p[0] and diff(p,a) in T]
        if not any(le(b,c) and le(d,a) for a,b in pairs for c,d in pairs):
            return False
    return True

# For fixed h, layer i consists of possible a_i, with b_(i-2)=h_i-a_i.
# Prune only by actual predecessor/successor edges and by the existence
# of some opposite-order state satisfying each required quotient inequality.
def orders(h):
    rows = [{x for x in range(at(C,i)+1) if 0<=h[i]-x<=at(C,i-2)}
            for i in range(len(h))]
    edges = [{(x,y) for x in rows[i] for y in rows[i+1]
              if allowed(C,i,x,y) and allowed(C,i-2,h[i]-x,h[i+1]-y)}
             for i in range(len(h)-1)]
    while all(rows):
        before = sum(map(len,rows))
        for i,edge in enumerate(edges):
            rows[i+1] &= {y for x,y in edge if x in rows[i]}
        for i in reversed(range(len(edges))):
            rows[i] &= {x for x,y in edges[i] if y in rows[i+1]}
        if not all(rows): return
        for i in range(len(C)):
            # Opposite trace at i dominates this colon at i, and vice versa.
            rows[i] = {x for x in rows[i] if x >= h[i+2]-max(rows[i+2])}
            if not rows[i]: return
            rows[i+2] = {y for y in rows[i+2] if h[i+2]-y <= max(rows[i])}
            if not rows[i+2]: return
        if sum(map(len,rows))==before: break
    if not all(rows): return
    def dfs(a):
        i = len(a)
        if i==len(h):
            t,b = a[:len(C)],tuple(h[j+2]-a[j+2] for j in range(len(C)))
            if all(side(p) for p in (t,b,ref(t,C),ref(b,C))):
                yield t,b
            return
        for x in rows[i]:
            if not i or (a[-1],x) in edges[i-1]:
                yield from dfs(a+(x,))
    yield from dfs(())

# No assumption about the original factors' ranks, planes through their
# vertices, or common divisors is used in the enumeration above.
cnt = Counter()
colon_data = Counter()
cases = []
for h in profiles(E,(1,4,10,19),{4:16},101):
    assert ref(h,E)[7]>=12
    cnt["full"] += 1
    opts = list(orders(h))
    cnt["with local order"] += bool(opts)
    both = [(a,b,c,d) for a,b in opts for c,d in opts if le(b,c) and le(d,a)]
    cnt["with paired orders"] += bool(both)
    cnt["labelled paired assignments"] += len(both)
    if both:
        print("h:",h,"paired assignments:",len(both),flush=True)
    for a,b,c,d in both:
        colon_data[10-b[2],sum(b)] += 1
        cases.append((h,b,d))
print("profile counts:",cnt,"colon (number of quadrics,length):",colon_data,flush=True)

# A split LM in a quadratic space with no common divisor gives these
# upper bounds, according to the embedding dimension of the colon by L.
nocap = [caps[max(1,4-(4-e))]+4**e for e in range(3)] + [2*caps[3]]
print("gcd-one length bounds:",nocap)
print("large plane traces (length,h4):",
      sorted({(sum(a),a[4]) for a in T if sum(a)>=43}))
H = list(profiles(U,(1,4,10),{3:6}))
print("coprime-cubic plane-colon maximum:",max(map(sum,H)),
      "maximizers:",[u for u in H if sum(u)==max(map(sum,H))])

def plane_obstruction(h,b):
    # For b=R/(J:Q1), a forced common M in its four quadrics divides Q2.
    # Since b_1=4 and I_2=M*R_1, b modulo M has length |b|-1.
    if not (b[1]==4 and 10-b[2]==4 and sum(b)>max(nocap)): return False
    for a in T:
        if sum(a)<sum(b)-1 or a[0]!=h[0]: continue
        if fits(diff(h,a),U): return False
    return True

print("paired assignments eliminated by the forced plane:",
      sum(plane_obstruction(h,b) or plane_obstruction(h,d) for h,b,d in cases),
      "of",len(cases))
```
