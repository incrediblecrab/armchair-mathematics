```python
from itertools import combinations, product
from functools import lru_cache
from math import comb
import numpy as np

# Center the seven doubles at delta_i=e_i-(1,...,1). Then sum W=0.
# In H={sum v_i=0}, G8 is the union of the 105 difference spaces.
# G7 is the union of their translates by -delta_u, where u is unmatched.
# Compute the maximum number of holes on ANY affine flat of each dimension.
P = np.array(list(product(range(3), repeat=6)), dtype=np.int16)
V = np.column_stack((P, -P.sum(axis=1)%3))
powers = 3**np.arange(5,-1,-1)
G = np.array([(V==1).sum(axis=1)==(V==2).sum(axis=1),
              (V==0).sum(axis=1)==1+(V==2).sum(axis=1)])
holes = {}
for d in range(7):
    coeff = np.array(list(product(range(3),repeat=d)),dtype=np.int16).reshape(3**d,d)
    worst = np.zeros(2,dtype=int)
    count = 0
    for piv in combinations(range(6),d):
        free = [j for j in range(6) if j not in piv]
        slots = [(i,j) for i in range(d) for j in free if j>piv[i]]
        offsets = np.zeros((3**len(free),6),dtype=np.int16)
        offsets[:,free] = np.array(list(product(range(3),repeat=len(free))),
                                   dtype=np.int16).reshape(len(offsets),len(free))
        params = np.array(list(product(range(3),repeat=len(slots))),
                          dtype=np.int16).reshape(3**len(slots),len(slots))
        for pp in np.array_split(params,max(1,(len(params)+63)//64)):
            B = np.zeros((len(pp),d,6),dtype=np.int16)
            B[:,np.arange(d),piv] = 1
            for z,(i,j) in enumerate(slots): B[:,i,j] = pp[:,z]
            ids = (((coeff@B)[:,None,:,:]+offsets[None,:,None,:])%3)@powers
            worst = np.maximum(worst,(~G[:,ids]).sum(axis=-1).max(axis=(1,2)))
            count += len(pp)
    holes[d] = tuple(map(int,worst))
    print("affine dimension",d,"directions",count,"maximum G8/G7 holes",holes[d],flush=True)

# Lower-bound restricted layers of a spanning cap by cutting at a heaviest
# affine hyperplane. Such a hyperplane's heaviest layer spans it: otherwise
# extend that layer's affine span by another cap point inside a hyperplane.
# Different quotient sums occupy disjoint cosets. Within each, use Kneser.
@lru_cache(None)
def kn(d,sizes):
    return min((sum((a+h-1)//h-1 for a in sizes)+1)*h
               for h in (3**i for i in range(d+1)))

def cross(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def hull(points):
    v=sorted(set(points))
    if len(v)<2: return v
    def half(seq):
        H=[]
        for x in seq:
            while len(H)>1 and cross(H[-2],H[-1],x)<=0: H.pop()
            H.append(x)
        return H
    return half(v)[:-1]+half(v[::-1])[:-1]

def inside(H,xy,den):
    if not H: return False
    H=[(den*x,den*y) for x,y in H]
    if len(H)==1: return xy==H[0]
    if len(H)==2:
        return (cross(*H,xy)==0 and
                all(min(x,y)<=z<=max(x,y) for x,y,z in zip(*H,xy)))
    return all(cross(a,b,xy)>=0 for a,b in zip(H,H[1:]+H[:1]))

# Rank-three cap bound 9, independently checked here; rank-two bound 4.
def maxcap(d):
    pts=np.array(list(product(range(3),repeat=d)),dtype=np.int16)
    pw=3**np.arange(d-1,-1,-1)
    third=(((-pts[:,None]-pts[None,:])%3)@pw).tolist()
    basis=[0]+list(map(int,pw))
    def go(S,ban,lo):
        best=len(S)
        for x in range(lo,len(pts)):
            if x not in ban:
                best=max(best,go(S+[x],ban|{x}|{third[x][y] for y in S},x+1))
        return best
    return go(basis,set(basis)|{third[x][y] for x,y in combinations(basis,2)},0)
capmax={0:1,1:2,2:maxcap(2),3:maxcap(3),4:16,5:16,6:16,7:16}
assert capmax[2]==4 and capmax[3]==9

# Exact middle-layer minima from the preceding spanning-cap enumeration.
prior={3:{8:[27],9:[27]},
       4:{8:[40],9:[47],10:[53,54],11:[72,76],12:[76,78,79],
          13:[80,81,81],14:[81]*4,15:[81]*4,16:[81]*5}}

def ranks(n,lim):
    return [-1] if not n else [d for d in range(min(lim,n-1)+1) if n<=capmax[d]]

@lru_cache(None)
def lower(d,n):
    if d==-1: return (1,)
    assert d in ranks(n,d)
    if n==d+1: return tuple(comb(n,j) for j in range(n+1))
    prof=[(x,y,n-x-y) for x in range(1,min(capmax[d-1],n-1)+1)
          for y in range(x+1) if 0<=n-x-y<=y]
    def moments(p): return tuple(sum(comb(x,i) for x in p) for i in (2,3))
    D=(3**d-1)//2
    totals=(comb(n,2)*((3**(d-1)-1)//2),comb(n,3)*((3**(d-2)-1)//2))
    ans=[3**d]*(n+1)
    valid=0
    for p in prof:
        if d-1 not in ranks(p[0],d-1): continue
        H=hull([moments(t) for t in prof if t[0]<=p[0]])
        # Other directions may have a single nonempty layer only if
        # the whole cap is nonspanning, which is not the case here.
        if not inside(H,tuple(a-b for a,b in zip(totals,moments(p))),D-1): continue
        for r1,r2 in product(ranks(p[1],d-1),ranks(p[2],d-1)):
            parts=[lower(r,m) for r,m in zip((d-1,r1,r2),p)]
            best=[[0]*3 for _ in range(n+1)]
            for k in product(*(range(v+1) for v in p)):
                j=sum(k); q=(k[1]-k[2])%3
                sz=tuple(sorted(t[i] for t,i in zip(parts,k)))
                best[j][q]=max(best[j][q],kn(d-1,sz))
            ans=[min(a,sum(b)) for a,b in zip(ans,best)]
            valid+=1
    assert valid,(d,n)
    for j,x in enumerate(prior.get(d,{}).get(n,[]),4):
        ans[j]=ans[n-j]=max(x,ans[j])
    assert ans==ans[::-1]
    return tuple(ans)

for d in range(4,8):
    print("spanning 16-cap rank",d,"lower bounds on layers 7,8:",lower(d,16)[7:9])

excluded={(1,15,0),(10,6,0),(12,2,2),(11,4,1)}
profiles=[(c,a,b) for c in range(16) for a in range(17-c)
          for b in [16-c-a] if a>=b and (a-b)%3==0 and (c,a,b) not in excluded]
for r in range(4,8):
    entirely=[]
    killed=left=0
    surviving_heavy=set()
    for p in profiles:
        psurv=0
        for rr in product(*(ranks(v,r-1) for v in p)):
            if sum(z+1 for z in rr)-1<r: continue
            # sum W=0 and |W|=16 imply its affine span is linear. In that
            # span, H has codimension one (W has nonconstant layers).
            ok=any(3**r-lower(r,16)[j]<3**(r-1)-holes[r-1][g]
                   for g,j in enumerate((8,7)))
            layers=[lower(z,v) for z,v in zip(rr,p)]
            for k in product(*(range(v+1) for v in p)):
                j=sum(k)
                if ok or j not in (7,8) or (k[1]-k[2])%3: continue
                var=[i for i in range(3) if 0<k[i]<p[i]]
                # Freeze any layers we do not need. All resulting sums
                # lie on a single affine flat of H of the indicated
                # dimension or less, regardless of the frozen choices.
                for h in range(1,len(var)+1):
                    for I in combinations(var,h):
                        dim=min(r-1,sum(rr[i] for i in I))
                        size=kn(dim,tuple(sorted(layers[i][k[i]] for i in I)))
                        if size>holes[dim][8-j]: ok=True; break
                    if ok: break
            if ok: killed+=1
            else:
                left+=1; psurv+=1
                surviving_heavy.add((max(p),rr[p.index(max(p))]))
        if not psurv: entirely.append(p)
    print("rank",r,"excluded/open profile-rank tuples",killed,left,
          "entirely excluded profiles",entirely,
          "open (largest layer size, its rank)",sorted(surviving_heavy),flush=True)
```
