```python
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import gcd, lcm

# Resolve the 13 positive-dimensional seven-point complement types.
# In each line c_i = F_i/D + X_i*y mod 1. A nonconstant ternary
# equality forces D*k*y = 0 for k a nonzero difference of triple
# slopes. All remaining y give the same labeled ternary signature.
lines = [
    ((0,0,0,0,0,1,1),5,(0,1,2,3,4,1,0)),
    ((0,0,0,0,0,1,1),5,(0,1,2,3,4,2,0)),
    ((0,0,0,0,1,1,1),4,(0,1,2,3,1,2,0)),
    ((0,0,0,0,1,1,1),5,(0,1,2,3,1,2,0)),
    ((0,0,0,0,1,1,1),5,(0,1,2,3,1,3,0)),
    ((0,0,0,1,1,1,2),3,(0,1,2,1,2,0,0)),
    ((0,0,1,1,1,1,2),4,(0,1,1,2,3,0,0)),
    ((0,0,1,1,1,1,2),4,(0,1,1,2,3,0,1)),
    ((0,0,1,1,2,2,3),2,(0,1,1,0,0,1,0)),
    ((0,0,1,1,2,3,3),2,(0,1,1,0,0,0,1)),
    ((0,1,2,3,4,5,6),1,(0,)*7),
    ((0,1,2,3,4,5,7),1,(0,)*7),
    ((0,1,2,3,5,6,7),1,(0,)*7),
]
tri = list(combinations_with_replacement(range(7),3))

def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u

def sub(m):
    u = m
    while True:
        yield u
        if not u:
            break
        u = (u-1)&m

def affine(n,C):
    return min(tuple(sorted(a*(j-i)%n for j in C)) for i in C
               for a in range(1,n) if gcd(n,a)==1)

def verify(n,C,selected):
    full = (1<<n)-1
    B = full ^ sum(1<<x for x in C)
    W = [((B<<t)&full)|(B>>(n-t)) for t in range(n)]
    # Independently enumerate every subset containing any translate;
    # every other base subset contributes one to the empty mask.
    support = {full^h for w in W for h in sub(full^w)}
    hist = Counter(sum(1<<t for t,w in enumerate(W) if S&w==w) for S in support)
    hist[0] = (1<<n)-len(support)
    assert all(x&y for x in selected for y in selected)
    I = sum(hist[m] for m in selected)
    N = sum(k for m,k in hist.items() if any(not m&z for z in selected))
    gain = ((1<<(n-7))-1)*I-N
    assert gain>0
    print("WIN n C selected_masks I N criterion lifted_surplus",
          n,C,selected,I,N,gain,128*gain,flush=True)
    raise SystemExit

def decide(n,C):
    windows = [sum(1<<((x+t)%n) for x in C) for t in range(n)]
    holes = [tuple(sub(w)) for w in windows]
    witness = {}
    for t,H in enumerate(holes):
        for h in H:
            witness[h] = witness.get(h,0) | (1<<t)
    nodes = hard = roots = 0
    # A singleton mask forces a common witness. Otherwise translate
    # a largest nonempty hole into C and fix it as a compulsory root.
    for h in holes[0]:
        m = witness[h]
        if not h or m.bit_count()<2:
            continue
        A = {y for t in bits(m) for y in holes[t] if y.bit_count()<=h.bit_count()
             and witness[y].bit_count()>=2}
        roots += 1
        if len(A)<=128:
            continue
        hard += 1
        wt = Counter(witness[y] for y in A)
        M = sorted((x for x in wt if x!=m),key=lambda x:(-wt[x],x.bit_count(),x))
        adj = [sum(1<<j for j,y in enumerate(M) if i!=j and x&y)
               for i,x in enumerate(M)]
        def search(p,score,sel):
            nonlocal nodes
            nodes += 1
            if score>128:
                verify(n,C,[m]+[M[i] for i in sel])
            # Each color class consists of pairwise disjoint masks.
            order,ub = [],[]
            rem,cost = p,0
            while rem:
                avail,price = rem,0
                while avail:
                    u = avail&-avail
                    i = u.bit_length()-1
                    rem ^= u
                    avail &= ~u & ~adj[i]
                    price = max(price,wt[M[i]])
                    order.append(i)
                    ub.append(cost+price)
                cost += price
            for i,z in zip(reversed(order),reversed(ub)):
                if score+z<=128:
                    return
                search(p&adj[i],score+wt[M[i]],sel+[i])
                p ^= 1<<i
        search((1<<len(M))-1,wt[m],[])
    return roots,hard,nodes

cache = {}
for j,(X,D,F) in enumerate(lines,1):
    slopes = [X[a]+X[b]+X[c] for a,b,c in tri]
    ks = {abs(x-y) for x,y in combinations(slopes,2) if x!=y}
    assert max(ks)<23 and gcd(23,D)==1
    den = {D*k for k in ks} | set(range(1,24))
    params = {(a//gcd(a,q),q//gcd(a,q)) for q in den for a in range(q)}
    reps = {}
    for a,q in params:
        n = lcm(D,q)
        C = tuple((f*(n//D)+a*x*(n//q))%n for x,f in zip(X,F))
        g = gcd(n,*C)
        n,C = n//g,tuple(c//g for c in C)
        if len(set(C))!=7:
            continue
        lab = {}
        sig = bytes(lab.setdefault((C[u]+C[v]+C[w])%n,len(lab)) for u,v,w in tri)
        if sig not in reps or (n,C)<reps[sig]:
            reps[sig] = (n,C)
    for n,C in sorted(reps.values()):
        tag = (n,affine(n,C))
        if tag not in cache:
            cache[tag] = decide(*tag)
    print("line",j,"ternary_types",len(reps),"representative_orders",
          sorted(Counter(n for n,C in reps.values()).items()),
          "cumulative_affine_reps",len(cache),flush=True)

print("ALL_13_LINES_ALPHA=128 OPT_SURPLUS=0; affine_reps",len(cache),
      "largest_order",max(n for n,C in cache),"anchored_roots coarse_survivors search_nodes",
      tuple(map(sum,zip(*cache.values()))),flush=True)
```
