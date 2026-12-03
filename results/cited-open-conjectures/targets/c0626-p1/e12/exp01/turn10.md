```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import numpy as np

# Turn 9 leaves two cases: the common within-layer direction space has
# dimension 3, or the profile is (13,3,0). Test both with integral bounds.
# Work with centered doubles delta_i=e_i-1, so sum W=0.
mins = {}
visits = Counter()
for d in range(4):
    pts = list(product(range(3), repeat=d))
    ix = {x:i for i,x in enumerate(pts)}
    add = [[ix[tuple((a+b)%3 for a,b in zip(x,y))] for y in pts] for x in pts]
    third = [[ix[tuple((-a-b)%3 for a,b in zip(x,y))] for y in pts] for x in pts]
    base = [0]+[ix[tuple(int(i==j) for i in range(d))] for j in range(d)]
    def extend(dp,x):
        return [dp[0]]+[s|{add[x][u] for u in t}
                        for s,t in zip(dp[1:]+[set()],dp)]
    def rec(S,ban,lo,dp):
        n = len(S)
        visits[d,n] += 1
        sizes = tuple(map(len,dp))
        mins[d,n] = tuple(map(min,zip(mins.get((d,n),sizes),sizes)))
        for x in range(lo,len(pts)):
            if x not in ban:
                rec(S+[x],ban|{x}|{third[x][y] for y in S},x+1,extend(dp,x))
    dp = [{0}]
    for x in base: dp = extend(dp,x)
    rec(base,set(base)|{third[x][y] for x,y in combinations(base,2)},0,dp)
assert max(n for d,n in mins if d==3)==9
mins[0,0]=(1,)
ranks={n:sorted(d for d,m in mins if m==n) for n in range(10)}
print("Minimum restricted layer sizes for caps in a common 3-space:")
for n in ranks:
    print(n,tuple(min(mins[r,n][j] for r in ranks[n]) for j in range(n//2+1)))

@lru_cache(None)
def layer(n,j):
    return (min(mins[r,n][j] for r in ranks[n]),
            min(ranks[n]) if 0<j<n else 0)

@lru_cache(None)
def sumlow(parts):
    # For 0<j<n the differences of j-sums span all cap differences:
    # exchange x for y while fixing j-1 other terms. Modulo a possible
    # stabilizer of dimension b, at least 1+max(0,r-b) cosets are met.
    return min((1+sum(max((v+3**b-1)//3**b,1+max(0,r-b))-1
                      for v,r in parts))*3**b for b in range(4))

def splitlow(p,k):
    return sumlow(tuple(sorted(layer(n,j) for n,j in zip(p,k))))

excluded={(1,15,0),(10,6,0),(12,2,2),(11,4,1)}
profiles=[(c,a,b) for c in range(16) for a in range(17-c)
          for b in [16-c-a] if a>=b and (a-b)%3==0 and (c,a,b) not in excluded]
left=[]
for p in profiles:
    if max(p)>9: continue
    choices=[]
    for k in product(*(range(v+1) for v in p)):
        j=sum(k)
        if j in (7,8) and (k[1]-k[2])%3==0:
            holes={8:23,7:26}[j]
            choices.append((splitlow(p,k)-holes,j,k,splitlow(p,k)))
    margin,j,k,lb=max(choices)
    if margin<=0: left.append(p)
    print("common rank 3",p,"best split",k,"size >=",lb,
          "G"+str(j)+" margin",margin)
print("Common rank 3 profiles still open:",left,flush=True)

# Exceptional profile: let A be its 13 points in the doubles' flat H.
# Rank <=3 is impossible. At rank 4 cut A by a heaviest 3-flat.
# For the 8-layer, use complementing inside A to count its 5-sums;
# only the cardinality is transferred, not the location of the holes.
# Contributions in different cut cosets are disjoint.
def heavybound(p):
    z=[0,0,0]
    for k in product(*(range(v+1) for v in p)):
        if sum(k)==5:
            q=(k[1]-k[2])%3
            z[q]=max(z[q],splitlow(p,k))
    return sum(z)
hp=[(u,v,13-u-v) for u in range(5,10) for v in range(u+1)
    if 0<=13-u-v<=v]
hb=[(heavybound(p),p) for p in hp]
print("rank-4 heavy cuts: (8-layer lower bound, cut)",sorted(hb))
print("Rank-4 thresholds: largest number of G8 holes is 54;",
      "independent turn-6 enumeration gives |Sigma_8(A)|=|Sigma_5(A)|=81.")

# At rank >=5 choose five independent disjoint pair differences in A.
# Audit disjointization explicitly on four vertices: the three disjoint
# wedges span the entire exterior square of their difference space over F3.
v=np.vstack((np.zeros((1,3),dtype=int),np.eye(3,dtype=int)))
w=np.array([np.cross(v[j]-v[i],v[l]-v[k])
            for i,j,k,l in ((0,1,2,3),(0,2,1,3),(0,3,1,2))])
det=int(w[0]@np.cross(w[1],w[2]))
assert det%3
print("Disjoint-wedge determinant:",det)
# Choose one term from each of the five pairs and two of the remaining
# three points of A. These are balanced 7-sums, requiring three distinct
# centers for the same 5-cube in G7 holes. Turn 8 gives capacity one.
print("rank >=5, (13,3,0): distinct G7 centers required/available = 3/1.")
```
