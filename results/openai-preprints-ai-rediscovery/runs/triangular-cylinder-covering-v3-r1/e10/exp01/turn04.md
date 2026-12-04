```python
import math, time, itertools
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Test the two oblique masks without pixelizing either base. Sample the
# tetrahedron on a uniformly translated (1/n)-lattice. With coordinates
# (t,x,y) scaled by n, slice k of an offset lattice has
#   nx = n-k-J columns, ny = k+I rows,
# I = [frac(y)<frac(t)], J = [frac(x)+frac(t)>1], ignoring null offsets.
# Its edge-only price is min(nx,ny). For even n the sum over slices is
# n^2/4+(I-J)*n/2, whose offset average is exactly n^2/4.
#
# Seek a fractional bipartite matching attaining that price in EVERY
# slice, simultaneously respecting both oblique line budgets. For the
# regular unit-edge metric, a primitive lattice direction v=(d,A,B)
# has squared physical length Q=d^2+A^2+B^2+d*(A-B) before division by n.
# Its line budget is 1/sqrt(Q): the projected lattice has fundamental
# area |det(C,U,V)|/(n^2*sqrt(Q)). Thus integer-checked feasible
# matchings for all four offset types certify the continuum bound even
# for arbitrary disconnected Borel masks along these four axes.

def norm2(v):
    d,A,B = v
    assert d>0 and math.gcd(d,math.gcd(A,B))==1
    return d*d+A*A+B*B+d*(A-B)

def shared(vs):
    for s in (-1,1):
        cs = [(B/d-.5)-s*(A/d+.5) for d,A,B in vs]
        rs = [math.sqrt(norm2(v))/v[0] for v in vs]
        for k in [-1,1]+[z+e*r for z,r in zip(cs,rs) for e in (-1,1)]:
            if abs(k)<=1+1e-12 and all(abs(z-k)>=r-1e-12 for z,r in zip(cs,rs)):
                return True
    return False

def certificate(n,I,J,vs,H=10**6):
    eqr=[]; eqc=[]; ur=[]; uc=[]
    shapes=[]; groups=[{},{}]; gindex=[[],[]]
    neq=nlong=N=0
    for k in range(n):
        X,Y=n-k-J,k+I
        if min(X,Y)==0: continue
        shapes.append((N,X,Y))
        for y in range(Y):
            for x in range(X):
                short,long=(y,x) if Y<=X else (x,y)
                eqr.append(neq+short); eqc.append(N)
                ur.append(nlong+long); uc.append(N)
                for i,(d,A,B) in enumerate(vs):
                    key=(d*x-A*k,d*y-B*k)
                    gindex[i].append(groups[i].setdefault(key,len(groups[i])))
                N+=1
        neq+=min(X,Y); nlong+=max(X,Y)
    assert 4*neq==n*n+2*n*(I-J)
    eq=coo_matrix((np.ones(N),(eqr,eqc)),shape=(neq,N+1)).tocsr()
    vals=[1.]*N
    off=nlong
    for i,v in enumerate(vs):
        m=len(groups[i])
        ur.extend(off+j for j in gindex[i]); uc.extend(range(N))
        vals.extend([math.sqrt(norm2(v))]*N)
        ur.extend(range(off,off+m)); uc.extend([N]*m); vals.extend([-1.]*m)
        off+=m
    ub=coo_matrix((vals,(ur,uc)),shape=(off,N+1)).tocsr()
    res=linprog(np.r_[np.zeros(N),1.],A_eq=eq,b_eq=np.ones(neq),
                A_ub=ub,b_ub=np.r_[np.ones(nlong),np.zeros(off-nlong)],
                bounds=(0,None),method='highs',options={'time_limit':4.})
    if not res.success: return None,res.message

    # Recover an EXACT integer packing. Rounding down leaves small
    # short-side deficits; refill them within the integer long-side caps.
    f=np.floor((H-4)*np.maximum(0,res.x[:N])).astype(np.int64)
    for start,X,Y in shapes:
        W=f[start:start+X*Y].reshape(Y,X)
        if Y>X: W=W.T
        cap=H-W.sum(axis=0)
        assert cap.min()>=0
        j=0
        for row in W:
            need=H-int(row.sum())
            assert need>=0
            while need:
                while cap[j]==0: j+=1
                add=min(need,int(cap[j]))
                row[j]+=add; cap[j]-=add; need-=add
        assert np.all(W.sum(axis=1)==H) and np.all(W.sum(axis=0)<=H)
    assert int(f.sum())==neq*H and f.min()>=0
    loads=[]
    for i,v in enumerate(vs):
        mass=np.zeros(len(groups[i]),dtype=np.int64)
        np.add.at(mass,gindex[i],f)
        loads.append(int(mass.max()))
    good=all(L*L*norm2(v)<=H*H for L,v in zip(loads,vs))
    return (good,loads,max(L*math.sqrt(norm2(v))/H for L,v in zip(loads,vs))),None

pairs=[
    ((1,1,1),(1,-2,1)),
    ((2,0,1),(1,-2,1)),
    ((2,1,1),(2,-3,1)),
    ((4,2,3),(2,-3,1)),
    ((1,2,1),(1,-3,1)),
    ((2,3,1),(2,-5,1)),
]
clock=time.monotonic()
for vs in pairs:
    if shared(vs):
        print("shared plane; omitted",vs); continue
    for n in (4,6,8,12,16,20,24,32):
        if time.monotonic()-clock>235: break
        results=[]
        for I,J in itertools.product(range(2),repeat=2):
            r,err=certificate(n,I,J,vs)
            if err:
                print("LP incomplete",vs,n,(I,J),err); break
            results.append(r)
        if len(results)!=4: break
        if all(r[0] for r in results):
            print("EXACT continuum exclusion",vs,"Q",list(map(norm2,vs)),
                  "n",n,"max line masses / 1000000 by offset type",
                  [r[1] for r in results])
            break
        print("four offset congestion bounds",vs,n,[round(r[2],6) for r in results])
```
