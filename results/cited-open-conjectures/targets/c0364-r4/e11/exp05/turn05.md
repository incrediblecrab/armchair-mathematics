```python
from itertools import combinations
from functools import reduce
from math import gcd

orders = [(0,0),(0,1),(0,2),(1,1)]
positions = [(2,5),(3,5),(3,6)]
gens = [
    "0010010 0011000 0010101 0101010 0100111 0101101 1100101 1001111 2011111 2111321 2112113",
    "0000110 0011000 0010101 0101101 1010110 1100101 1101011 1101110 0211121 2012112",
    "0000110 0001001 0011000 1000001 1010110 0110111 1101110 0201111 1211312 1212131",
    "0000110 0001001 0010101 1001010 0111001 1010110 1011001 1100101 0201111 1211122 1212211",
]
mins = ["2122222 2212323", "2212222", "1212222", "1212222 2222222"]

def vectors(s):
    return [tuple(map(int,t)) for t in s.split()]

def dot(a,b):
    return sum(i*j for i,j in zip(a,b))

def det(matrix):
    a = [list(row) for row in matrix]
    n = len(a)
    sign,prev = 1,1
    for i in range(n-1):
        p = next((p for p in range(i,n) if a[p][i]), None)
        if p is None:
            return 0
        if p!=i:
            a[p],a[i] = a[i],a[p]
            sign = -sign
        pivot = a[i][i]
        for j in range(i+1,n):
            for k in range(i+1,n):
                a[j][k] = (pivot*a[j][k]-a[j][i]*a[i][k])//prev
        prev = pivot
    return sign*a[-1][-1]

def facets(G):
    out = set()
    for B in combinations(G,6):
        w = tuple((-1)**i*det([b[:i]+b[i+1:] for b in B]) for i in range(7))
        s = [dot(w,g) for g in G]
        if max(s)==0:
            s,w = [-x for x in s],tuple(-x for x in w)
        if min(s)>=0 and max(s)>0:
            div = reduce(gcd,w)
            out.add(tuple(x//div for x in w))
    return sorted(out)

def tableau_arrays(h,d):
    def part(ts,ds):
        return [sum(x for x,t in zip(ds,ts) if i<t) for i in range(8)]
    a,b,c = (part(h[s],d[s]) for s in (slice(3),slice(3,5),slice(5,7)))
    k,rem = divmod(sum(a)+sum(b)+sum(c),8)
    assert rem==0
    v = [k-i for i in reversed(c)]
    cells = [(r,j) for r in range(8) for j in reversed(range(a[r],v[r]))]
    idx = {c:t for t,c in enumerate(cells)}
    top = [idx.get((r-1,j),-1) for r,j in cells]
    right = [idx.get((r,j+1),-1) for r,j in cells]
    n = sum(t>0 for t in b)
    used,word,ret = [0]*n,[0]*len(cells),[]
    def visit(t):
        if t==len(cells):
            arr = [0]*64
            for (r,j),z in zip(cells,word):
                arr[8*r+z-1]+=1
            ret.append(tuple(arr))
            return
        lo = word[top[t]]+1 if top[t]>=0 else 1
        up = word[right[t]] if right[t]>=0 else n
        for z in range(lo,up+1):
            if used[z-1]==b[z-1] or (z>1 and used[z-2]==used[z-1]):
                continue
            word[t]=z
            used[z-1]+=1
            visit(t+1)
            used[z-1]-=1
    visit(0)
    return ret

for (p,q),gs,ms in zip(orders,gens,mins):
    h = (2,4,6)+positions[p]+positions[q]
    j = next(i for i,t in enumerate(h) if t%2)
    L = [[(8 if i==j else 0) for i in range(7)]]
    for i in range(7):
        if i!=j:
            b = [0]*7
            b[i],b[j] = 1,(-h[i]*pow(h[j],-1,8))%8
            L.append(b)
    assert abs(det(L))==8
    G = vectors(gs)
    assert all(dot(g,h)%8==0 for g in G)
    F = facets(G)
    print("order",p,q,"facets",len(F),flush=True)
    for x in vectors(ms):
        exceptional = []
        for f in F:
            div = reduce(gcd,(dot(b,f) for b in L))
            margin,rem = divmod(dot(x,f),div)
            assert rem==0 and margin>=1
            if margin>1:
                exceptional.append((f,div,margin))
        print("minimum",x,"primitive facet margins >1 (normal, divisor, margin)",
              exceptional,flush=True)
        a = tableau_arrays(h,x)
        assert len(set(a))==len(a)==4
        D = [[t-z for t,z in zip(row,a[0])] for row in a[1:]]
        support = [i for i in range(64) if any(row[i] for row in D)]
        minor = next(((ix,d) for ix in combinations(support,3)
                      if (d:=det([[row[i] for i in ix] for row in D]))!=0),None)
        if minor:
            ix,d = minor
            print("tableau projection (row,letter), one-based", [divmod(i,8) for i in []] or
                  [(i//8+1,i%8+1) for i in ix],
                  "points",[tuple(row[i] for i in ix) for row in a],
                  "affine minor",d,flush=True)
        else:
            print("four base tableaux are affinely dependent",flush=True)
```
