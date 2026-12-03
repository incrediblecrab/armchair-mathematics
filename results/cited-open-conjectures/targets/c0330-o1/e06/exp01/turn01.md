```python
from itertools import combinations, combinations_with_replacement, product
from math import comb

P = [(i,j) for i in range(6) for j in range(i+2,6)]
g = [max(sum(bool({a,b} & set(I)) for a,b in P)
         for I in combinations(range(6), min(p,6))) for p in range(47)]
f = [0,0,0,1,3,6,10]
print("path-complement edges, degrees, hit maxima:", len(P),
      [sum(v in e for e in P) for v in range(6)], g[:7])

def exchanges(m,D):
    d,o = m-4,m-6
    lam = o*d+11-D
    return [p for p in range(1,o+1)
            if p*(d-p) <= g[p]+1+lam
            and (o-p)*d+p*p+22-D >=
                min(10+f[i]-(d-p)*i for i in range(min(p,6)+1))]

def internal(m,D,r):
    d,o = m-4,m-6
    lam = o*d+11-D
    a = d-5-r
    ans = []
    for U in range(lam+1):
        for h in range(min(comb(o,2),lam-U)+1):
            for j in range(o+1):
                if not (j <= 2*h <= j*(j-1)): continue
                if U < max(0,a)*(o-j) or U+2*h < o*a+j: continue
                ans.append((U,h,j))
    return ans

for D in range(79,92):
    ps = exchanges(14,D)
    print("m14 D",D,"p",ps,"internal if p<=3",
          internal(14,D,min(3,max(ps,default=0))))

# Enumerate degree triples of one 3-cover, relaxing h to their sum.
# For each heavy cover column, f_i is the number of rows masking it.
# Unmasked rows charge their H-degrees, including the clique and its
# disjoint contribution of >=r_i-2 edges per masked row.
def root(m):
    d = m-4
    profiles = []
    for rs in combinations_with_replacement(range(min(d,9)+1),3):
        B = 2*sum(rs)-6-2*(m//10)
        if B < d: continue
        heavy = [r for r in rs if r>=4]
        ranges = []
        for r in heavy:
            k = r-2
            top = min(d-r, (B-k*(k-1))//(k+1))
            ranges.append(range(top+1))
        for fs in product(*ranges):
            S0 = sum(d-fv for fv in fs)
            if d+S0 > B: continue
            # E=sum(deg_H-|M|) >=0.  On the unmasked rows
            # sum |M| <= 2(d-f_i), since every 3-cover contains i.
            E0 = max([0]+[(r-2)*(r-3+fv)-2*(d-fv)
                           for r,fv in zip(heavy,fs)])
            if d+S0+E0 <= B:
                profiles.append((rs,fs,B))
    return profiles

for m in range(10,51):
    d,o=m-4,m-6
    D=comb(m,2)-m+m//10+1
    ps=exchanges(m,D)
    prof=root(m)
    if prof or m<=15:
        print("m",m,"Dmin",D,"p",ps,"root relaxation",len(prof),
              "triples",sorted(set(z[0] for z in prof))[:60])

# Verify the final local obstruction for every subgraph of the path complement.
bad=0
for mask in range(1<<len(P)):
    es={e for j,e in enumerate(P) if mask>>j&1}
    deg=[sum(i in e for e in es) for i in range(6)]
    bad+=any(deg[a]>=4 and deg[b]>=4 and (a,b) not in es
             for a,b in combinations(range(6),2))
print("subgraphs with two nonadjacent degree-four vertices:",bad,"of",1<<len(P))
```
