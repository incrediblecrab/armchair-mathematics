```python
from itertools import combinations, combinations_with_replacement, product
from collections import defaultdict, Counter
from functools import lru_cache
from hashlib import sha256
from time import monotonic
import numpy as np

# Exhaust degree-one generators with at least one narrow invariant factor.
# Only that factor's width is bounded; the other two spectra are unbounded.
start = monotonic()

def lr(a, b, v, cap=4):
    if any(x > y for x,y in zip(a,v)) or sum(a)+sum(b) != sum(v):
        return 0
    cells = [(i,j) for i in range(len(v)) for j in range(v[i]-1,a[i]-1,-1)]
    idx = {p:k for k,p in enumerate(cells)}
    top = [idx.get((i-1,j),-1) for i,j in cells]
    right = [idx.get((i,j+1),-1) for i,j in cells]
    word = [0]*len(cells)
    used = [0]*len(b)
    def visit(k,lim):
        if k == len(cells): return 1
        lo = word[top[k]]+1 if top[k]>=0 else 0
        hi = min(cells[k][0],len(b)-1,word[right[k]] if right[k]>=0 else len(b))
        ans = 0
        for z in range(lo,hi+1):
            if used[z]>=b[z] or (z and used[z]>=used[z-1]): continue
            word[k]=z; used[z]+=1
            ans+=visit(k+1,lim-ans)
            used[z]-=1
            if ans==lim: break
        return ans
    return visit(0,cap)

rows=[]
for r in range(1,8):
    items=[]; sizes=defaultdict(list)
    for I in combinations(range(8),r):
        p=tuple(i-j for j,i in reversed(tuple(enumerate(I))))
        item=(sum(1<<j for j in I),p)
        items.append(item); sizes[sum(p)].append(item)
    for pos,(i,a) in enumerate(items):
        for j,b in items[pos:]:
            for k,v in sizes[sum(a)+sum(b)]:
                if lr(a,b,v,2)==1:
                    rows.append((i,j,k))
                    if i!=j: rows.append((j,i,k))
I,J,K=np.array(sorted(rows),dtype=np.int32).T
assert len(set(rows))==len(rows)==8499
inc=np.array([[(m>>j)&1 for j in range(8)] for m in range(256)],dtype=np.int32)
pc=inc.sum(axis=1).astype(np.int32)
# For lambda=alpha, nu=mu+delta, a Horn slack is
# alpha[I]-delta[K]+E.row @ gaps(mu). J <= K componentwise.
E=np.array([pc[J&((1<<j)-1)]-pc[K&((1<<j)-1)] for j in range(1,8)],dtype=np.int32).T
assert E.min()==0
U,inverse=np.unique(E,axis=0,return_inverse=True)
inverse=inverse.ravel()
order=np.argsort(inverse,kind="stable")
starts=np.r_[0,np.flatnonzero(np.diff(inverse[order]))+1]
assert np.array_equal(U,E[order[starts]])

def mask(g): return sum(1<<j for j,v in enumerate(g) if v)
def loss(m):
    l=[0]+[j+1 for j in range(7) if m>>j&1]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(l,l[1:]))
L=list(map(loss,range(128)))
pop=[m.bit_count() for m in range(128)]
def partition(g): return tuple(sum(g[j:]) for j in range(8))
def canon(ga,gb,gv):
    z=(tuple(ga),tuple(gb),tuple(reversed(gv)))
    return min(tuple(sorted(z)),tuple(sorted(g[::-1] for g in z)))
def pat(z):
    p=tuple(map(mask,z))
    return min(tuple(sorted(p)),tuple(sorted(int(f"{m:07b}"[::-1],2) for m in p)))

@lru_cache(None)
def profiles(ma,delta):
    # At position i either at least one gap vanishes, fixing gaps(mu)_i
    # to max(0,delta[i+1]-delta[i]), or both gaps are positive and can
    # be raised together. This gives every support compatible with delta.
    diff=tuple(delta[j]-delta[j+1] for j in range(7))
    result=[]
    for free in range(128):
        b=tuple(max(0,-v)+((free>>j)&1) for j,v in enumerate(diff))
        nv=tuple(x+v for x,v in zip(b,diff))
        mb,mv=mask(b),mask(nv)
        if L[ma]+L[mb]+L[mv]==12 and 12<=pop[ma]+pop[mb]+pop[mv]<=17:
            result.append((mb,mv,b,tuple(j for j in range(7) if free>>j&1)))
    return result

def minima(req,b,free):
    # Exact Dickson-frontier certificate for this profile:
    # pick a violated inequality. Every feasible extension increments at
    # least one free coordinate with a positive coefficient in this row.
    # No increment can exceed the largest initial positive deficit because
    # coefficients are nonnegative integers. Keep precisely the leaves
    # whose single-coordinate predecessors all violate an inequality.
    deficit=req-U@b
    sel=deficit>0
    if not sel.any():
        return [b]
    D=deficit[sel]; A=U[sel][:,list(free)]
    if not free or np.any(np.max(A,axis=1)==0):
        return []
    choices=[tuple(map(int,np.flatnonzero(row))) for row in A]
    seq=sorted(range(len(D)),key=lambda i:(len(choices[i]),-int(D[i]),i))
    end=int(D.max())
    out=[]; seen=set()
    def dfs(x,sl):
        if x in seen: return
        seen.add(x)
        h=next((i for i in seq if sl[i]<0),None)
        if h is None:
            if all(not x[j] or np.any(sl<A[:,j]) for j in range(len(free))):
                y=list(b)
                for j,q in zip(free,x): y[j]+=q
                out.append(tuple(y))
            return
        for j in choices[h]:
            assert x[j]<end
            y=list(x); y[j]+=1
            dfs(tuple(y),sl+A[:,j])
    dfs((0,)*len(free),-D)
    return sorted(out)

# A residual with zero alpha-width is exactly (0,rho,rho), so the
# preceding minima remove *all* decompositions preserving alpha-width.
# To test smaller widths, only prior generators of the same ordered
# support can occur. Subtract their three gap vectors, test dominance,
# trace and all closed Horn inequalities. Determinant shifts are fixed
# by normalizing the two inputs to end in zero.
basis=defaultdict(list)
seen_counts={}
examples={}
for width in (2,3):
    st=Counter(); newkeys=set(); patterns=set(); lows=[]; bycount=Counter()
    proof=sha256(); complete=True
    for cols in combinations_with_replacement(range(1,8),width):
        if monotonic()-start>235:
            complete=False; break
        ga=tuple(cols.count(i) for i in range(1,8))
        ma=mask(ga)
        if L[ma]>12: continue
        alpha=partition(ga)
        av=(inc@alpha)[I]
        for delta in product(range(1,width),repeat=8):
            # Strict rank-one and complementary Weyl inequalities imply
            # 1 <= nu_i-mu_i <= width-1, excluding widths zero and one.
            if sum(delta)!=sum(alpha): continue
            pro=profiles(ma,delta)
            if not pro: continue
            dv=(inc@delta)[K]
            req=np.maximum.reduceat((1-av+dv)[order],starts)
            diff=tuple(delta[j]-delta[j+1] for j in range(7))
            for mb,mv,b,free in pro:
                st["profiles"]+=1
                sols=minima(req,b,free)
                proof.update(repr((cols,delta,mb,mv,sols)).encode()+b"\n")
                if sols: st["feasible_profiles"]+=1
                for gb in sols:
                    st["common_shift_minima"]+=1
                    gv=tuple(x+y for x,y in zip(gb,diff))
                    key=canon(ga,gb,gv)
                    mu=partition(gb)
                    nu=tuple(x+y for x,y in zip(mu,delta))
                    assert np.min(av-dv+E@gb)>=1
                    smaller=False
                    for wa,ha,hb,hv,hd in basis[ma,mb,mv]:
                        if wa>=width: continue
                        if any(x<y for g,h in ((ga,ha),(gb,hb),(gv,hv)) for x,y in zip(g,h)): continue
                        ra=tuple(x-y for x,y in zip(ga,ha))
                        rb=tuple(x-y for x,y in zip(gb,hb))
                        rd=tuple(x-y for x,y in zip(delta,hd))
                        assert sum(partition(ra))==sum(rd)
                        if np.min((inc@partition(ra))[I]-(inc@rd)[K]+E@rb)>=0:
                            smaller=True; break
                    if smaller:
                        st["smaller_width_residual"]+=1; continue
                    basis[ma,mb,mv].append((width,ga,gb,gv,delta))
                    st["marked_generators"]+=1
                    newkeys.add(key); patterns.add(pat(key))
                    if key not in seen_counts:
                        cap=1000000 if width==2 else 4
                        c=lr(mu,alpha,nu,cap)
                        seen_counts[key]=c
                        examples.setdefault((width,c),(alpha,mu,nu,cols,delta))
                        if c<4: lows.append((alpha,mu,nu,c))
    for k in newkeys: bycount[seen_counts[k]]+=1
    print("minimum marked side width",width,"complete",complete,dict(st),
          "distinct generator orbits",len(newkeys),"support orbits reached",len(patterns),
          "unit counts (4 capped for width 3)",sorted(bycount.items()),
          "profile/frontier replay SHA256",proof.hexdigest(),
          "canonical basis SHA256",sha256(repr(sorted(newkeys)).encode()).hexdigest(),
          "low",lows[:8],"seconds",round(monotonic()-start,1),flush=True)
    print("controls",[(k,v) for k,v in examples.items() if k[0]==width][:4],flush=True)
    if not complete or lows: break
```
