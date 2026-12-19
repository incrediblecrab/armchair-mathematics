```python
from math import comb
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow

pc = int.bit_count
cells = [(a,z,b) for a in range(6) for z in range(32) for b in range(27)]
def product(x,m):
    a,z,b = x
    k = (1 << (m-5))-1
    return (5-a+pc(z&k) >= (m+2)//2 and
            b+pc(z&~k) <= (36-m-6)//2)
def weight(x):
    return comb(5,x[0])*comb(26,x[2])

# Independent check of the feasible families attaining the three proposed
# bounds. Compute both minima from maximum unions, including all diagonals.
pop = np.array([pc(i) for i in range(32)],dtype=np.int16)
sizes = {}
for m in (6,8,10):
    S = [x for x in cells if product(x,m)]
    a,z,b = np.array(S,dtype=np.int16).T
    aa,bb = a[:,None]+a,b[:,None]+b
    mxu = np.minimum(5,10-aa)+pop[z[:,None]|z]+np.minimum(26,bb)
    mxuc = np.minimum(5,aa)+5-pop[z[:,None]&z]+np.minimum(26,52-bb)
    sizes[m] = sum(map(weight,S))
    print("left dimension, cells, weight, intersection min, omission min, violates 8-left cap:",
          m,len(S),sizes[m],36-int(mxuc.max()),36-int(mxu.max()),
          any(a>pc(z&7) for a,z,b in S))
    assert 36-mxuc.max()==2 and 36-mxu.max()==6
P,Q = sizes[8],sizes[6]

# Replay on individual cells, with no neighborhood quotient. A feasible
# integer packing on conflict edges certifies the upper bound without
# trusting the optimizer's flow value or residual reachability computation.
ideal = [[y for y in range(32) if pc(y)==pc(z) and
          all(pc(y%2**h)>=pc(z%2**h) for h in range(1,6))]
         for z in range(32)]
d1 = np.array([[min(pc(x&y) for x in s for y in t) for t in ideal]
               for s in ideal],dtype=np.int16)
d0 = np.array([[min(pc(31^(x|y)) for x in s for y in t) for t in ideal]
               for s in ideal],dtype=np.int16)
C = [(a,z,b) for a,z,b in cells
     if max(5-2*a,0)+d1[z,z]+max(2*b-26,0)>=2
     and max(2*a-5,0)+d0[z,z]+max(26-2*b,0)>=6]
a,z,b = np.array(C,dtype=np.int16).T
aa,bb = a[:,None]+a,b[:,None]+b
bad = ((np.maximum(5-aa,0)+d1[z[:,None],z]+np.maximum(bb-26,0)<2) |
       (np.maximum(aa-5,0)+d0[z[:,None],z]+np.maximum(26-bb,0)<6))
assert not bad.diagonal().any()
W = np.array([weight(x) for x in C],dtype=np.int64)
ref = {m:np.array([product(x,m) for x in C]) for m in sizes}
assert all(int(W[v].sum())==sizes[m] for m,v in ref.items())
N = [int.from_bytes(r.tobytes(),"little") for r in np.packbits(bad,axis=1,bitorder="little")]
pin = [j for j,(a,z,b) in enumerate(C) if a>pc(z&7)]
mins = []
for j in sorted(pin,key=lambda j:(N[j].bit_count(),j)):
    if not any((N[i]&~N[j])==0 for i in mins):
        mins.append(j)
sup = {i:np.array([(N[i]&~v)==0 for v in N]) for i in mins}
mins.sort(key=lambda i:-int(W[sup[i]&~ref[8]].sum()))

def packing_upper(v,m):
    left = np.flatnonzero(v&~ref[m])
    right = np.flatnonzero(v&ref[m])
    l,r = len(left),len(right)
    i,j = np.nonzero(bad[np.ix_(left,right)])
    s,t = l+r,l+r+1
    cap = np.r_[W[left],W[right],np.minimum(W[left[i]],W[right[j]])]
    assert cap.max(initial=0)<2**31
    g = csr_matrix((cap.astype(np.int32),
                   (np.r_[np.full(l,s),l+np.arange(r),i],
                    np.r_[np.arange(l),np.full(r,t),l+j])),shape=(t+1,t+1))
    f = maximum_flow(g,s,t).flow[:l,l:l+r].tocoo()
    f.eliminate_zeros()
    load = np.zeros(len(C),dtype=np.int64)
    assert (f.data>0).all() and bad[left[f.row],right[f.col]].all()
    np.add.at(load,left[f.row],f.data)
    np.add.at(load,right[f.col],f.data)
    assert (load<=W).all()
    # Each edge unit forces one unit to be lost at an omitted endpoint.
    return int(W[v].sum())-int(f.data.sum(dtype=np.int64))

v = np.ones(len(C),dtype=bool)
first_global = None
bounds = []
for k,i in enumerate(mins):
    if first_global is None and packing_upper(v,8)<=P:
        first_global = k
    vi = v&~bad[i]
    u,m = min((packing_upper(vi,m),m) for m in (6,8,10))
    bounds.append((u,k,C[i],m))
    v &= ~sup[i]
assert all(not v[i] for i in pin)
unpinned = packing_upper(v,8)
print("first number of excluded minimal pins giving unrestricted remainder <= P:",
      first_global if first_global is not None else (len(mins) if unpinned<=P else None))
print("no-pin upper:",unpinned,"minimal pins:",len(mins))
print("largest pinned packing bounds (upper, order, pin, reference dimension):",
      sorted(bounds,reverse=True)[:8])
print("pinned cases above attainable 6/30 weight:",sum(u>Q for u,*_ in bounds),
      "sharp shifted-pin deficit from preceding exhaustive bounds:",P-Q)
```
