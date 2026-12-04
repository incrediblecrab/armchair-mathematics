```python
from itertools import permutations, product
from collections import Counter
from functools import reduce
from math import lcm
import numpy as np

# Noncommuting four-state permutation programs: at EVERY layer the
# relative permutation can be ANY four-cycle. Allow a final fresh bit
# with an arbitrary state-dependent (possibly merging) sign readout.
#
# Relabel the output states to normalize the false transition to I.
# Flipping this input and relabeling again replaces the true-transition
# cycle by its inverse. Subsequent arbitrary cycles remain arbitrary
# under these relabelings. At layer one all cycles are conjugate by
# permutations fixing the starting state 0.
cycles = []
for pi in permutations((1,2,3)):
    seq = (0,)+pi
    p = tuple(seq[(seq.index(i)+1)%4] for i in range(4))
    inv = tuple(p.index(i) for i in range(4))
    if p < inv:
        cycles.append(inv)
assert len(cycles)==3

def orient(v):
    return next((x for x in v if x),1)==1

readouts = []
for v in product(((1,0),(-1,0),(0,1),(0,-1)),repeat=4):
    b,d = zip(*v)
    if orient(b) and orient(d):
        readouts.append((b,d))
B,D = (np.array(x,dtype=np.int64) for x in zip(*readouts))

# Long programs: on zero-sum real rows and for ANY four-cycle P,
# A=(I+P)/2 has norm <= 1/sqrt(2). Indeed, in cyclic order,
# <v,Pv>=(v0+v2)(v1+v3)=-(v0+v2)^2. D=(I-P)/2 has norm <=1.
# Both preserve zero total; every D kills the uniform row u.
# Starting with ||e0-u||=sqrt(3/4), each coordinate of a centered
# row v has |v_j| <= sqrt(3/4)||v|| by projecting e_j off u.
# Consequently at length n, the normalized mass at every state is
# >= 1/4 - (3/4)2^(-n/2), while the sum of absolute singleton rows
# there is <= (3n/4)2^(-(n-1)/2). The latter is <= the former for
# n>=12: at 12 use sqrt(2)<3/2; both error terms decrease thereafter.
assert 3*(3*12//2+1) < 2**6 and 13**2 < 2*12**2
print("all prefix lengths >=12 certified pointwise, independently of cycle sequence")

def full_rows(n,j):
    ds = [0]*n
    for i in reversed(range(n)):
        j,ds[i] = divmod(j,3)
    assert not j
    r = np.array([[1,0,0,0]],dtype=np.int64)
    for d in ds:
        y = r[:,cycles[d]]
        r = np.concatenate((r+y,r-y),axis=0)
    return r,tuple(ds)

def classify(a,den,supp):
    act = [i for i,x in enumerate(a) if x]
    n = len(a)
    active_mask = sum(1<<i for i in act)
    assert sum(x*x for x in a)<=den*den
    if np.any((supp & active_mask)==active_mask):
        return "common",1,None
    # Eliminate dominated projected masks, retaining a genuine support
    # witness for every maximal projection. Nonnegative costs suffice.
    masks = []
    for m in sorted(set(int(x) & active_mask for x in supp),
                    key=int.bit_count,reverse=True):
        if not any((m & t)==m for t in masks):
            masks.append(m)
    vv = [tuple((m>>i)&1 for i in act) for m in masks]
    aa = [a[i] for i in act]
    c = [0]*len(act)
    for h in range(301):
        if min(c)>0:
            L = lcm(*c)
            r = [x*(L//y) for x,y in zip(aa,c)]
            z = sum(x*y for x,y in zip(aa,r))
            if h*z<=den*den*L:
                return "mix",h,None
            w = [t*t for t in r]
        else:
            r = None
            w = [x*x if not y else 0 for x,y in zip(aa,c)]
        def cost(v):
            return sum(x*u for x,u in zip(w,v))
        best = max(vv,key=cost)
        if r is not None and z*z>den*den*cost(best):
            return "STRICT HIT",h,(act,r,z,cost(best))
        c = [x+y for x,y in zip(c,best)]
    return "unresolved",300,None

def search():
    # R[:,0] is the unnormalized mass; R[:,1:] are singleton rows.
    R = np.array([[[1,0,0,0]]],dtype=np.int64)
    for n in range(12):
        stats = Counter()
        hardest = None
        den = 1<<n
        need = np.flatnonzero(np.any(np.abs(R[:,1:]).sum(axis=1)>R[:,0],axis=1))
        stats["pointwise sequences"] = len(R)-len(need)
        for jj in need:
            a0 = np.abs(B @ R[jj,1:].T)
            a1 = np.abs(D @ R[jj,0])
            nums = np.column_stack((a0,a1))
            ids = np.flatnonzero(nums.sum(axis=1)>den)
            stats["readout l1"] += len(readouts)-len(ids)
            if not len(ids):
                continue
            spec,ds = full_rows(n,int(jj))
            assert np.array_equal(spec[0],R[jj,0])
            assert np.array_equal(spec[1<<np.arange(n)],R[jj,1:])
            s0 = spec @ B[ids].T
            s1 = spec @ D[ids].T
            for k,j in enumerate(ids):
                supp = np.concatenate((np.flatnonzero(s0[:,k]), den+np.flatnonzero(s1[:,k])))
                a = tuple(map(int,nums[j]))
                tag,h,wit = classify(a,den,supp)
                stats[tag] += 1
                if tag in ("STRICT HIT","unresolved"):
                    print(tag,n,ds,readouts[j],a,den,wit,flush=True)
                    return
                if tag=="mix" and (hardest is None or h>hardest[0]):
                    hardest = (h,ds,readouts[j],a)
        print("prefix length",n,"cycle sequences",len(R),"terminal representatives",len(B),
              "exact certificates",dict(stats),"hardest mixture",hardest,flush=True)
        if n<11:
            children = []
            for p in (cycles if n else cycles[:1]):
                Y = R[:,:,p]
                children.append(np.concatenate((R+Y,R[:,:1]-Y[:,:1]),axis=1))
            R = np.stack(children,axis=1).reshape(-1,n+2,4)
    print("COMPLETE for arbitrary length, all real weights, and an arbitrary terminal bit")

search()
```
