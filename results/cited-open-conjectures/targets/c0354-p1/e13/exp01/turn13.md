```python
from functools import cache
from itertools import product
from math import comb, prod
from pathlib import Path
import gzip, json, tempfile
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

# Couple the two slices for i=1,j=0 at (25,4,4), instead of adding
# independent RHS maxima. Allow arbitrary subfamilies in both slices.
# Retaining bit 1 gives parameters (24,3,4); bit 0 gives (24,5,4).
# Test every pair of Katona product envelopes, not just optimal radii.
D = 24
B = 1260872
out = Path(tempfile.mkdtemp(prefix="coupled-slice17-"))

def L(n,k):
    return sum(comb(n,j) for j in range(k+1))

def specification(bit,r):
    p,q = (3,4) if bit else (5,4)
    t = (D-p-q)//2-r
    assert t >= 0
    return p+2*r, p+r, q+2*t, t

def size(bit,r):
    x,h,y,t = specification(bit,r)
    return 2*L(x,x-h)*L(y,t)

# Alignment is WLOG for the maximum over independently positioned
# envelopes. Apply the same left-shift sorting network to the two
# slice families on the retained coordinates. Shifts preserve the
# full family's constraints, cardinalities and inclusions. On a
# container a shift sorts the labels left-block < free < right-block:
# if their order is inverted it permutes them, otherwise it changes
# nothing. Verify the elementary comparator on all outside counts.
for bit in (0,1):
    for r in range(8+bit):
        x,h,y,t = specification(bit,r)
        for i,j in product(range(3),repeat=2):
            sizes = (x,1,y)
            if i==j and sizes[i]<2:
                continue
            for xl in range(x-(i==0)-(j==0)+1):
                for yr in range(y-(i==2)-(j==2)+1):
                    def good(a,b):
                        return (xl+a*(i==0)+b*(j==0)>=h and
                                yr+a*(i==2)+b*(j==2)<=t)
                    v,w = good(1,0),good(0,1)
                    assert ((v or w),(v and w)) == ((v,w) if i<=j else (w,v))

@cache
def profiles(lengths):
    z = np.array(list(product(*(range(k+1) for k in lengths))),dtype=np.int16)
    w = np.array([prod(comb(k,int(v)) for k,v in zip(lengths,a)) for a in z],
                 dtype=np.int64)
    return z, np.cumsum(z,axis=1), w

def solve(r1,r0):
    x1,h1,y1,t1 = specification(1,r1)
    x0,h0,y0,t0 = specification(0,r0)
    ends = sorted({0,x1,x1+1,x0,x0+1,D})
    lengths = tuple(y-x for x,y in zip(ends,ends[1:]))
    z,pre,w = profiles(lengths)
    def inside(x,h,t):
        i = ends.index(x)-1
        return (pre[:,i]>=h)&(pre[:,-1]-pre[:,i+1]<=t)
    a = inside(x1,h1,t1)
    b = inside(x0,h0,t0)
    left,wl = z[a],w[a]
    right,wr = z[b],w[b]
    assert int(wl.sum())==size(1,r1) and int(wr.sum())==size(0,r0)
    nl,nr = len(wl),len(wr)
    source,sink = nl+nr,nl+nr+1
    total = int(wl.sum()+wr.sum())
    lens = np.array(lengths)
    # Opposite placement within each block minimizes common 1s and
    # common 0s simultaneously. Across different values of the fixed
    # bit the other 24 coordinates must provide all four of each.
    bad = []
    ri = [source]*nl + list(range(nl,nl+nr))
    ci = list(range(nl)) + [sink]*nr
    data = wl.tolist()+wr.tolist()
    for i,x in enumerate(left):
        diff = x+right-lens
        c = (np.maximum(diff,0).sum(axis=1)<4)|(np.maximum(-diff,0).sum(axis=1)<4)
        bad.append(c)
        js = np.flatnonzero(c)
        ri.extend([i]*len(js))
        ci.extend((nl+js).tolist())
        data.extend([total+1]*len(js))
    net = coo_matrix((np.array(data,dtype=np.int64),(ri,ci)),
                     shape=(sink+1,sink+1)).tocsr()
    mf = maximum_flow(net,source,sink)
    # For any bad profile pair, uniformly permute a conflicting pair
    # within each block. The two marginals are uniform on the respective
    # orbits, so their selected fractions sum to at most 1. Hence a flow
    # in the small graph upper-bounds even non-orbit-invariant families.
    f = mf.flow[:nl,nl:nl+nr].tocoo()
    assert np.all(f.data>=0)
    assert all(bad[int(i)][int(j)] for i,j in zip(f.row,f.col))
    fc = f.tocsr()
    assert np.all(fc.sum(axis=1).A.ravel()<=wl)
    assert np.all(fc.sum(axis=0).A.ravel()<=wr)
    ub = total-int(f.data.sum())
    residual = net-mf.flow
    residual.eliminate_zeros()
    reach = set(breadth_first_order(residual,source,directed=True,
                                     return_predecessors=False).tolist())
    sel1 = [i for i in range(nl) if i in reach]
    sel0 = [j for j in range(nr) if nl+j not in reach]
    # The complementary cut attains the upper bound using whole profiles.
    assert sum(int(wl[i]) for i in sel1)+sum(int(wr[j]) for j in sel0)==ub
    for i in sel1:
        assert not bad[i][sel0].any()
    # Check within each slice as well, directly from the paper's definitions.
    for zz,ii,bit in ((left,sel1,1),(right,sel0,0)):
        if ii:
            kept=zz[ii]
            for x in kept:
                diff=kept+x-lens
                assert int(np.maximum(diff,0).sum(axis=1).min())+bit>=4
                assert int(np.maximum(-diff,0).sum(axis=1).min())+1-bit>=4
    rec = dict(r1=r1,r0=r0,blocks=lengths,upper=ub,
               flow=[[int(i),int(j),int(v)] for i,j,v in zip(f.row,f.col,f.data) if v],
               selected_one=sel1,selected_zero=sel0)
    return ub,total,rec

matrix=[]
independent_wins=[]
results=[]
with gzip.open(out/"couplings.jsonl.gz","wt") as stream:
    for r1 in range(9):
        row=[]
        for r0 in range(8):
            exact,total,rec=solve(r1,r0)
            row.append(exact)
            results.append((exact,r1,r0))
            if total>B:
                independent_wins.append((r1,r0,total,exact,total-exact))
            stream.write(json.dumps(rec,separators=(",",":"))+"\n")
        matrix.append(row)
assert matrix[4][3]==B
print("Independent products by radius: bit 1",[size(1,r) for r in range(9)],
      "bit 0",[size(0,r) for r in range(8)])
print("Pairs whose independent slice counts exceed B; entries are",
      "(r1,r0,uncoupled count,exact coupled maximum,forced deletions):",
      independent_wins)
r1=max(range(9),key=lambda r:size(1,r))
r0=max(range(8),key=lambda r:size(0,r))
print("Independent maximizers",r1,r0,"uncoupled",size(1,r1)+size(0,r0),
      "coupled",matrix[r1][r0],
      "minimum sets outside those two envelopes for a strict winner",
      max(0,B+1-matrix[r1][r0]))
print("All 72 coupled optima, rows r1, columns r0:",matrix)
print("Maximum",max(results)[0],"attaining radii",
      [(i,j) for v,i,j in results if v==max(results)[0]],
      "exact flow and cut certificates",str(out))
```
