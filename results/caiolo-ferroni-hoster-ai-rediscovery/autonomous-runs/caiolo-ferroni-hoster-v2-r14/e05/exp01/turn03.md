```python
from itertools import combinations
from math import comb
from fractions import Fraction as Q
import numpy as np

lines = sorted({tuple(sorted((a,b,a^b))) for a,b in combinations(range(1,32),2)})
planes = sorted({tuple(sorted((a,b,c,a^b,a^c,b^c,a^b^c)))
                 for a,b,c in combinations(range(1,32),3) if a^b!=c})
dis = np.array([[set(l).isdisjoint(f) for l in lines] for f in planes],dtype=np.int64)
G = dis.T@dis
I = np.eye(155,dtype=np.int64)
assert (dis.sum(axis=0)==64).all() and (dis.sum(axis=1)==64).all()
assert ((G-16*I)@(G-128*I)==(4096-16)*(4096-128)//155).all()
# The disjoint-line degree is 112; 64 is the line/PLANE disjointness degree.
inter = np.array([[i!=j and not set(l).isdisjoint(m) for j,m in enumerate(lines)]
                  for i,l in enumerate(lines)],dtype=np.int64)
assert (inter.sum(axis=0)==42).all()
fano = [set(l) for l in lines if max(l)<8]
local = []
for m in range(128):
    chosen = [fano[i] for i in range(7) if m>>i&1]
    j = len(chosen)
    af = 8+8*j
    vf = af+6+2*sum(any(p not in l for l in chosen) for p in range(1,8))
    local.append((j,af,vf))

def minorants(values):
    J = range(len(values))
    out = set()
    for a,c,d in combinations(J,3):
        v2 = 2*(Q(values[d]-values[c],d-c)-Q(values[c]-values[a],c-a))/(d-a)
        v1 = Q(values[c]-values[a],c-a)-Q(a+c-1,2)*v2
        v0 = values[a]-a*v1-comb(a,2)*v2
        if all(v0+v1*j+v2*comb(j,2)<=values[j] for j in J):
            z = tuple(120*t for t in (v0,v1,v2))
            assert all(t.denominator==1 for t in z)
            out.add(tuple(map(int,z)))
    assert out
    return out

def balanced_pairs(total,bins):
    a,b = divmod(total,bins)
    return (bins-b)*comb(a,2)+b*comb(a+1,2)

ans = []
for k in range(156):
    n = 31+2*k
    pairs = comb(k,2)
    low = max(balanced_pairs(3*k,31),0,pairs-56*k,
              balanced_pairs(3*(155-k),31)-31*105+42*k)
    high = min(pairs,21*k,comb(155-k,2)-31*105+42*k)
    # Spectrum of the binary line intersection graph: 42,11,-3
    # (point/line incidence has row Gram matrix 14I+J).
    high = min(high,(42*k*k+11*k*(155-k))//310)
    assert low<=high,(k,low,high)
    x = np.arange(low,high+1,dtype=np.int64)
    def lower(values,count,first,second):
        return np.maximum.reduce([a*count+c*first+d*second for a,c,d in minorants(values)])
    def score(b,j):
        return 21*n-425*(b+j) if b+j>=2 else 0
    lb0 = lower([score(0,j) for j in range(6)],3472,112*k,4*(pairs-x))
    lb1 = lower([score(1,j) for j in range(5)],2170,56*k,4*x)
    fixed = (155-k)*(21*n-425*3)+k*(21*n-425*5)
    lowerD0 = 1024*(Q(int((lb0+lb1).min()),120)+fixed+1428*n)
    # Moment bound for the smallest possible number of empty ambient lines.
    e120 = lower([1,0,0,0,0,0],3472,112*k,4*(pairs-x))
    emin = (int(e120.min())+119)//120
    amin = max(1024,4096*(n-85)+64*emin)
    wmax = 4096*n
    badF = 0 if k>91 else 155*(155-k)//(32*k+155-k)
    penalty = 2*badF*max([0]+[wmax*af-amin*vf for j,af,vf in local if j<=k])
    ans.append((k,lowerD0,lowerD0-penalty,badF,amin))
def runs(ks):
    result = []
    for k in ks:
        if result and result[-1][1]==k-1:
            result[-1] = (result[-1][0],k)
        else:
            result.append((k,k))
    return result
print("unconditionally certified toggle counts:",runs(k for k,_,v,_,_ in ans if v>0))
print("certified if every hyperplane is spanned:",runs(k for k,v,_,_,_ in ans if v>0))
for k in (0,5,10,15,20,25,30,35,40,45,50,60,80,100,155):
    print("k, D' lower, actual D lower, upper #missing pairs, A lower:",ans[k])
print("exact masks covered:",sum(comb(155,k) for k,_,v,_,_ in ans if v>0),"of",2**155)
```
