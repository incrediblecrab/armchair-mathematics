```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
from math import comb

# Paired banks: K_(u+a) and K_(u+b) sharing K_u, with no A--B edges
# between their private parts. Two disjoint double-stars have no edges
# between components. Each center and each private leaf class independently
# chooses a union of the three bank classes U,A,B as its bank neighborhood.
def bits(z):
    while z:
        v = z & -z
        yield v.bit_length()-1
        z ^= v

def link(g,i,j):
    g[i] |= 1<<j
    g[j] |= 1<<i

def graph(u,a,b,roles,leaves):
    cap = [u,a,b]
    adj = [7,3,5]  # class loops stand for cliques
    for i,mask in enumerate(roles):
        j = len(adj)
        adj.append(0)
        cap.append(1 if i%2==0 else leaves[i//2])
        for h in bits(mask):
            link(adj,h,j)
    for x in (3,7):
        link(adj,x,x+1)
        link(adj,x,x+2)
        link(adj,x+2,x+3)
    return adj,cap

def split_add(g,cap,x,y):
    # Tag the two actual endpoints separately, including for a same-class pair.
    rem = cap[:]
    rem[x] -= 1
    rem[y] -= 1
    ids = [i for i,t in enumerate(rem) if t]+[x,y]
    weights = [t for t in rem if t]+[1,1]
    gg = [sum(1<<j for j,b in enumerate(ids) if g[a]>>b&1) for a in ids]
    link(gg,len(gg)-2,len(gg)-1)
    return gg,weights,ids

def missing(g,cap):
    for x in range(len(cap)):
        for y in range(x,len(cap)):
            if (x!=y or cap[x]>=2) and not (g[x]>>y&1):
                yield x,y

def oracle(g,cap,s,k):
    n = len(g)
    full = (1<<n)-1
    @lru_cache(None)
    def omega(mask,left):
        if not mask:
            return 0
        b = mask & -mask
        x = b.bit_length()-1
        val = left[x] if g[x]&b else min(1,left[x])
        return max(omega(mask^b,left),val+omega((mask^b)&g[x],left))
    @lru_cache(None)
    def dfs(last,mask,left,depth):
        if omega(mask,left)<s:
            return None
        if depth==k:
            return ()
        nxt = full if last<0 else g[last]
        for x in bits(nxt):
            if left[x]:
                ll = list(left)
                ll[x] -= 1
                w = dfs(x,mask&g[x],tuple(ll),depth+1)
                if w is not None:
                    return (x,)+w
        return None
    w = dfs(-1,full,tuple(cap),0)
    dfs.cache_clear()
    omega.cache_clear()
    return w

def assess(g,cap,s,k):
    if oracle(g,cap,s,k) is not None:
        return "original",None,0
    passed = 0
    for x,y in missing(g,cap):
        gg,cc,_ = split_add(g,cap,x,y)
        if oracle(gg,cc,s,k) is None:
            return "failed",(x,y),passed
        passed += 1
    return "saturated",None,passed

def size(g,cap):
    return sum(comb(t,2) for i,t in enumerate(cap) if g[i]>>i&1) + sum(
        cap[i]*cap[j] for i,j in combinations(range(len(g)),2) if g[i]>>j&1)

# Explicit threshold-order negative-excess control. U has size 2, A has 1,
# B has 4, and all outer vertices see B, except one center seeing A+B.
# k=7, d=3, so at m=15 each component can have two leaves on each side.
s,k = 4,7
roles = (6,4,4,4,4,4,4,4)
g,cap = graph(2,1,4,roles,(2,2,2,2))
m = sum(cap)-s
base = comb(s,2)+s*m+m-m//14
out = assess(g,cap,s,k)
print("negative control: k,s,m,edges,target,status,first failed class pair,passed:",
      k,s,m,size(g,cap),base,*out)
if out[1]:
    gg,cc,ids = split_add(g,cap,*out[1])
    val,path = next((t,w) for t in range(s-1,-1,-1)
                    if (w:=oracle(gg,cc,t,k)) is not None)
    print("maximum center size after failed addition:",val,
          "path in split classes:",path,"split-to-original map:",ids)

def ak(k):
    return (3*(2**(k//2-1))-2 if k%2==0 else 2**((k+1)//2)-2)

# Exact class and budget filters, valid for arbitrary double-star
# multiplicities and even a variable number h>=2 of components:
# cross-component nonedges force every role to see a bank K_s.
# For a missing A--B edge its common K_s lies in U plus a clique in the
# forest (size <=2). Since s>=4 it uses U. Any outer vertices of this
# clique must therefore see all of U,A,B, costing d extra incidences each.
# If both private banks have size <s, every outer role must see U, which
# gives >=s-3 universal vertices whenever the A--B test is feasible.
def search():
    total = Counter()
    by_h = Counter()
    examples = []
    remaining = []
    for s in range(4,13):
        for d in range(0,13):
            for u in range(s+d-1):
                for a in range(1,(s+d-u)//2+1):
                    b = s+d-u-a
                    if a>b:
                        continue
                    for h in (2,3,4,5,6):
                        total["bank/number-of-components choices"] += 1
                        if u+2<s:
                            total["no common clique for A--B"] += 1
                            continue
                        if b<s:
                            total["forced universal reduction"] += 1
                            continue
                        # excess = binom(d,2)-ab-d-h+floor(m/a_k)
                        #          + sum_v (bank_degree(v)-s).
                        # Test at the most favorable floor=1.
                        allowance = a*b+d+h-2-comb(d,2)
                        forced = max(0,s-u)*d
                        if allowance<forced:
                            total["budget below forced incidences"] += 1
                            continue
                        total["survivors of aggregate bounds"] += 1
                        by_h[h] += 1
                        remaining.append((s,d,u,a,b,h,allowance,forced))
                        if len(examples)<12:
                            examples.append(remaining[-1])
    return total,by_h,remaining,examples

total,by_h,remaining,examples = search()
print("aggregate exact elimination:",dict(total))
print("survivors by component count",sorted(by_h.items()))
print("first survivors (s,d,u,a,b,h,allowance,forced):",examples)

# For two components exhaust the actual attachment masks of every aggregate
# survivor. At minimum two leaves/side, incrementing multiplicities cannot
# decrease excess, since the nonnegative bank surcharge is paid per vertex.
def two_components():
    out = Counter()
    first = None
    for s,d,u,a,b,h,allowance,forced in remaining:
        if h!=2:
            continue
        def weight(mask):
            return sum(w for j,w in enumerate((u,a,b)) if mask>>j&1)
        def om(mask):
            return (u if mask&1 else 0)+max(a if mask&2 else 0,b if mask&4 else 0)
        masks = [z for z in range(1,8) if om(z)>=s]
        sides = list(product(masks,repeat=2))
        comps = []
        for left,right in combinations_with_replacement(sides,2):
            r = left+right
            cost = sum((weight(z)-s)*(1+i%2) for i,z in enumerate(r))
            if cost<=allowance:
                comps.append((r,cost))
        for (r,cr),(t,ct) in combinations_with_replacement(comps,2):
            if cr+ct>allowance or all(z&1 for z in r+t):
                continue
            if any(om(x&y)<s for x in r for y in t):
                continue
            gg,cc = graph(u,a,b,r+t,(2,2,2,2))
            @lru_cache(None)
            def clique(z):
                if z==0:
                    return 0
                x = (z&-z).bit_length()-1
                zz = z^(1<<x)
                return max(clique(zz), (cc[x] if gg[x]>>x&1 else 1)+clique(zz&gg[x]))
            if any(clique(gg[x]&gg[y])<s for x,y in missing(gg,cc)):
                continue
            out["all local conditions"] += 1
            for k in (7,8,9):
                for ell in range(2,10):
                    sizes = (ell,)*4
                    gg,cc = graph(u,a,b,r+t,sizes)
                    m=sum(cc)-s
                    if m<ak(k) or size(gg,cc)>=comb(s,2)+s*m+m-m//ak(k):
                        continue
                    result = assess(gg,cc,s,k)
                    out[result[0]] += 1
                    if first is None or result[0]=="saturated":
                        first=(s,k,u,a,b,r,t,sizes,size(gg,cc),m,result)
                    if result[0]=="saturated":
                        return out,first
    return out,first

print("two-component detailed stage:",two_components())
```
