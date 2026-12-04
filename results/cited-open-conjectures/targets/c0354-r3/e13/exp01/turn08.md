```python
from math import comb
from functools import lru_cache
import numpy as np
import sympy as sp

H = 13
words = np.arange(1 << H, dtype=np.int16)
pre = np.zeros((H + 1, len(words)), dtype=np.int8)
for h in range(1, H + 1):
    pre[h] = pre[h-1] + ((words >> (h-1)) & 1)
k = pre[-1]
peak = np.max(2*pre - np.arange(H+1, dtype=np.int8)[:,None], axis=0)

# Check the boundary classification and cap equivalences on all
# self-compatible profiles, before imposing particular values of p,q.
allprof = []
pins = []
for a in range(H+1):
    for b in range(H+1):
        for u in words[peak >= np.maximum(2*a, 2*k+2*b-H)]:
            v = (a, int(u), b)
            allprof.append(v)
            assert a+b <= 6
            if a+b == 6:
                pins.append(v)
A, U, B = np.array(allprof, dtype=np.int16).T
ordered = [(i,(1 << (2*i+e))-1,6-i) for i in range(7) for e in (0,1)]
assert set(pins) == set(ordered)
edges = []
for z,(i,v,b) in enumerate(ordered):
    h = v.bit_count()
    pair_peak = np.max(pre[:,v,None]+pre[:,U]-np.arange(14)[:,None], axis=0)
    compatible = pair_peak >= np.maximum(i+A, h+k[U]+b+B-H)
    cap = (A+h-pre[h,U] <= h-i) & (k[U]-pre[h,U]+B <= H-h-b)
    assert np.array_equal(compatible, cap)
    for t,(a2,u2,b2) in enumerate(ordered):
        if t <= z:
            continue
        j = int(np.max(pre[:,v]+pre[:,u2]-np.arange(14)))
        if j >= max(i+a2,h+u2.bit_count()+b+b2-H):
            edges.append((z,t))
assert edges == [(z,z+1) for z in range(13)]
print("Self-compatible profiles:",len(allprof),"boundary:",len(pins),
      "pin compatibility edges:",edges,flush=True)

# For the six overlap edges L_{i-1},S_i, certify the exact differences
# from the two adjacent products as polynomial identities in m,d.
m,d = sp.symbols("m d")
@lru_cache(None)
def binpoly(t,j):
    return sp.prod(t-r for r in range(j))/sp.factorial(j)
@lru_cache(None)
def sumpoly(t,j):
    return sp.expand(sum(binpoly(t,r) for r in range(j+1)))
for i in range(1,7):
    c = 7-i
    al,lo = sumpoly(m-1,i),sumpoly(m-1,i-1)
    be,ro = sumpoly(d-1,c),sumpoly(d-1,c-1)
    overlap = al*ro + lo*be
    left = 2*sumpoly(m,i)*sumpoly(d-2,c-1)
    right = 2*sumpoly(m-2,i-1)*sumpoly(d,c)
    assert sp.Poly((d-1)*(overlap-left) -
                   ((d-1)*lo-c*(al+lo))*(be-ro),m,d).is_zero
    assert sp.Poly((m-1)*(overlap-right) -
                   ((m-1)*ro-i*(be+ro))*(al-lo),m,d).is_zero
print("Overlap-pin edges: both adjacent-product difference identities verified for all six.")
# lo/(al+lo) <= i/m and ro/(be+ro) <= c/d by counting the mean rank
# in a uniform Hamming ball. Positive differences would then require
# i/m > c/(d-1) AND c/d > i/(m-1), which cannot both hold.

def S(t,j):
    return sum(comb(t,r) for r in range(j+1))

# Rebuild lower witnesses independently of both the shifted compatibility
# test and the clique covers. Minimize intersection and common omissions
# directly on each profile pair, even within the same profile.
for p,q,expected in [(2,2,17298),(2,3,24728),(2,4,34934),
                     (3,3,33798),(2,10,219692)]:
    vals = [2*S(p+2*i,i)*S(q+12-2*i,6-i) for i in range(7)]
    P = max(vals)
    i = vals.index(P)
    parts = []
    for a in range(min(p,i)+1):
        for b in range(min(q,6-i)+1):
            us = words[(a+2*i-pre[2*i] <= i) & (k-pre[2*i+1]+b <= 6-i)]
            parts.extend((a,int(u),b) for u in us)
    assert sum(comb(p,a)*comb(q,b) for a,u,b in parts) == P
    kept = [(a,u,b) for a,u,b in parts if a+b<6]
    size = sum(comb(p,a)*comb(q,b) for a,u,b in kept)
    assert size == expected
    a,u,b = np.array(kept,dtype=np.int16).T
    min_inter = min_omit = p+q+H
    for s in range(0,len(u),64):
        sl = slice(s,s+64)
        aa = a[sl,None]+a
        bb = b[sl,None]+b
        middle_inter = k[u[sl,None] & u]
        middle_omit = H-k[u[sl,None] | u]
        min_inter = min(min_inter,int((np.maximum(p-aa,0)+middle_inter+
                                       np.maximum(bb-q,0)).min()))
        min_omit = min(min_omit,int((np.maximum(aa-p,0)+middle_omit+
                                     np.maximum(q-bb,0)).min()))
    assert min_inter >= p and min_omit >= q
    print((p,q),"split index",i,"interior profiles",len(kept),
          "ordered pairs including diagonals",len(kept)**2,
          "size/P",(size,P),"exact minima",(min_inter,min_omit),flush=True)
```
