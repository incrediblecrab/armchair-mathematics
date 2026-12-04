```python
import itertools as it
import math
from fractions import Fraction as Fr
import numpy as np

C = np.array([[-1,1,4],[4,-1,1],[1,4,-1]], dtype=np.int64)
K = np.array([[-3,5,17],[17,-3,5],[5,17,-3]], dtype=np.int64)
assert np.array_equal(C.T @ K, 76*np.eye(3))
vs = [v for v in it.product(range(-3,4), repeat=3)
      if v > (0,0,0) and sum(x*x for x in v) <= 14]
G = np.array([v for v in vs if v[0]%2 == v[1]%2 == v[2]%2])
F = np.array([v for v in vs if sum(v)%2 == 0])

def rot(q):
    s,x,y,z = q
    return [[s*s+x*x-y*y-z*z,2*(x*y-s*z),2*(x*z+s*y)],
            [2*(x*y+s*z),s*s-x*x+y*y-z*z,2*(y*z-s*x)],
            [2*(x*z-s*y),2*(y*z+s*x),s*s-x*x-y*y+z*z]]

qs = [(s,x,y,z) for s in range(1,13)
      for x,y,z in it.product(range(-5,6),repeat=3)
      if math.gcd(s,x,y,z)==1 and (s+max(abs(x),abs(y),abs(z)))**2<=2*s*s
      and abs(x)+abs(y)+abs(z)<=s]
assert all((s,y,z,x) in set_q for set_q in [set(qs)] for s,x,y,z in qs)
h = np.array([sum(v*v for v in q) for q in qs])
M = np.array([rot(q) for q in qs])
A,E = M@C,M@K

# Cyclic relabeling and uniform scaling put the largest stretch at coordinate 3.
# The two axis competitors at the least and greatest stretches give
# PQ/2 <= 6 sqrt(18*323) (min stretch / max stretch) / 76.
assert 36*18*323*31**2 < 9*76**2*64**2

# First try proving an entire stretch ordering at once. The normalized inverse
# stretches in decreasing order are (1,t,u), 0<=u<=t<=1, a convex combination
# of the three prefix indicators. For a fixed witness, its norm is bounded
# by the largest of the three prefix norms.
def prefix_bound(L,H,order):
    terms = L[:,order].T[None,:,:] * H[:,order,None]
    return int(abs(np.cumsum(terms,axis=1)).sum(2).max(1).min())

orders = [(0,1,2),(1,0,2)]
whole = np.zeros((len(qs),2),dtype=bool)
for k in range(len(qs)):
    for j,o in enumerate(orders):
        L = int(abs(A[k,:,o[0]]).sum())*prefix_bound(E[k],F,list(o))
        U = int(abs(E[k,:,o[2]]).sum())*prefix_bound(A[k],G,list(o[::-1]))
        whole[k,j] = min(L,U) <= 3*76*int(h[k])**2

T = 65536
L0 = 31*T//64
assert (32*128*T*T*int(max(h))**2) < 2**63
def enclosing_norms(mats,H,lo,hi):
    # All lengths below are in units of 1/(2T), before matrix normalization.
    Y = (H[None,:,:]*(lo+hi)[:,None,:]) @ mats.transpose(0,2,1)
    center = abs(Y).sum(2)
    radius = ((hi-lo)*abs(mats).sum(1)) @ abs(H).T
    return center.min(1), (center+radius).min(1), np.maximum(0,(center-radius).min(1))

def exact_point(k,a,b):
    D = math.lcm(a.denominator,b.denominator)
    i,j = int(a*D),int(b*D)
    p = abs((A[k].astype(object)*[i,j,D]) @ G.T).sum(0)
    f = abs((E[k].astype(object)*[D*j,D*i,i*j]) @ F.T).sum(0)
    P = Fr(int(min(p)),int(h[k])*D)
    Q = Fr(int(min(f)),76*int(h[k])*i*j)
    return (P*Q/2,qs[k],a,b,P,Q,tuple(map(int,G[p.argmin()])),tuple(map(int,F[f.argmin()])))

nodes = [(k,L0,T,L0,T) for k in range(len(qs)) if not whole[k].all()]
print("rotations, entire orderings certified by prefixes, rotations left:",
      len(qs),int(whole.sum()),len(nodes),flush=True)
nbox = norder = ninterval = 0
unresolved = []
while nodes:
    children = []
    for pos in range(0,len(nodes),256):
        block = np.array(nodes[pos:pos+256],dtype=np.int64)
        k,l,r,b,t = block.T
        nbox += len(k)
        covered = (whole[k,0] | (l>=t)) & (whole[k,1] | (b>=r))
        # A singleton on the line a=b is in both orderings, not in neither.
        covered &= ~((l==t)&(b==r)&(l==r)&~whole[k].any(1))
        norder += int(covered.sum())
        block = block[~covered]
        if not len(block):
            continue
        k,l,r,b,t = block.T
        lo = np.column_stack((l,b,np.full(len(k),T)))
        hi = np.column_stack((r,t,np.full(len(k),T)))
        rlo = T*T//hi
        rhi = (T*T+lo-1)//lo
        pc,pu,_ = enclosing_norms(A[k],G,lo,hi)
        _,qu,ql = enclosing_norms(E[k],F,rlo,rhi)
        target = 6*76*(2*T)**2*h[k]**2
        for jj in np.flatnonzero(pc*ql > target):
            row = list(map(int,block[jj]))
            kk,ll,rr,bb,tt = row
            cert = exact_point(kk,Fr(ll+rr,2*T),Fr(bb+tt,2*T))
            assert cert[0]>3
            print("COUNTEREXAMPLE: score,q,a,b,P,Q,z,w",cert,flush=True)
            raise SystemExit
        need = pu*qu > target
        ninterval += int((~need).sum())
        for kk,ll,rr,bb,tt in block[need].tolist():
            if rr-ll<=1 and tt-bb<=1:
                unresolved.append((kk,ll,rr,bb,tt))
                continue
            def halves(x,y):
                return [(x,y)] if y-x<=1 else [(x,(x+y)//2),((x+y)//2,y)]
            children.extend((kk,i,j,v,w) for i,j in halves(ll,rr) for v,w in halves(bb,tt))
    nodes = children

bad = sorted({row[0] for row in unresolved})
print("boxes visited, pruned by order, pruned by interval, unresolved:",
      nbox,norder,ninterval,len(unresolved))
print("rotations certified for the whole normalized stretch square:",len(qs)-len(bad))
print("unresolved quaternions:", [qs[k] for k in bad[:30]])
if unresolved:
    top = max(exact_point(k,Fr(l+r,2*T),Fr(b+t,2*T)) for k,l,r,b,t in unresolved)
    print("best exact unresolved midpoint: score,q,a,b,P,Q,z,w",top)
```
