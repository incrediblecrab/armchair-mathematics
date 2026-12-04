```python
import itertools as it
import math
from fractions import Fraction as Q
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Full tetrahedron, without staircase erosion. Use ordered coordinates
# 0 <= a <= b <= c <= 1, (x,y,z)=(c-b/2-1/2,a-b/2,b).
# Split unit grid cubes by fractional-coordinate order into tetrahedra.
dirs = [(0,0,1),(1,0,0),(3,4,5),(0,1,0),(1,1,0)]
perms = list(it.permutations(range(3)))
eye = np.eye(3,dtype=int)
origin = (0,0,0)
def vertices(p):
    x = np.zeros(3,dtype=int)
    v = [origin]
    for j in reversed(p):
        x = x+eye[j]
        v.append(tuple(map(int,x)))
    return v
verts = list(map(vertices,perms))
def walls(p):
    i,j,k = p
    return [(-eye[i],0),(eye[i]-eye[j],0),(eye[j]-eye[k],0),(eye[k],1)]
faces = [[(tuple(map(int,n)),v) for n,v in walls(p)] for p in perms]
def dot(n,x):
    return sum(i*j for i,j in zip(n,x))

# In the line quotient all projected edges lie in n.X = integer, with
# primitive n parallel to d cross e for a Boolean edge vector e. Extend
# the walls to full lines. Use all pair intersections. Where there is a
# parallel facet, use all possible one-sided limits, never the value of
# a closed indicator on the wall itself.
def stencil(d):
    k = next(i for i in range(3) if d[i])
    u,v = [i for i in range(3) if i!=k]
    def offset(t):
        return (Q(t[u])-Q(d[u]*t[k],d[k]),Q(t[v])-Q(d[v]*t[k],d[k]))
    normals = set()
    for e in it.product([0,1],repeat=3):
        n = tuple(map(int,np.cross(d,e)))
        h = math.gcd(*n)
        if h:
            if next(t for t in n if t)<0: h=-h
            normals.add(tuple(t//h for t in n))
    pts = set()
    for n,m in it.combinations(sorted(normals),2):
        det = n[u]*m[v]-n[v]*m[u]
        if not det: continue
        def levels(n):
            return range(sum(min(0,i) for i in n),1+sum(max(0,i) for i in n))
        for i,j in it.product(levels(n),levels(m)):
            pts.add((Q(i*m[v]-j*n[v],det),Q(j*n[u]-i*m[u],det)))
    rays = set()
    for W in faces:
        for n,b in W:
            if dot(n,d)==0:
                x,y = n[v],-n[u]
                h = math.gcd(x,y)
                rays.update([(x//h,y//h),(-x//h,-y//h)])
    rays = sorted(rays,key=lambda r: math.atan2(r[1],r[0]))
    tests = []
    for (x,y),(z,w) in zip(rays,rays[1:]+rays[:1]):
        tests.append((x+z,y+w) if (x+z,y+w)!=(0,0) else (-y,x))
    tests = tests or [(0,0)]
    S = [[] for _ in perms]
    for j,W in enumerate(faces):
        for X,Y in pts:
            lo,hi = [],[]
            side=[]
            for n,b in W:
                f=b-n[u]*X-n[v]*Y
                slope=dot(n,d)
                if slope==0:
                    if f<0: break
                    if f==0: side.append(n)
                elif slope>0: hi.append(f/slope)
                else: lo.append(f/slope)
            else:
                L=min(hi)-max(lo)
                if L<=0: continue
                for l,(x,y) in enumerate(tests):
                    if all(n[u]*x+n[v]*y <= 0 for n in side):
                        S[j].append((X,Y,l,L))
    scale = math.lcm(abs(d[k]),*(z.denominator for s in S for rec in s for z in rec[:2]))
    mult = math.lcm(*(rec[3].denominator for s in S for rec in s))
    packed = [[(int(X*scale),int(Y*scale),l,int(w*mult)) for X,Y,l,w in s] for s in S]
    def key(t):
        return ((d[k]*t[u]-d[u]*t[k])*(scale//d[k]),
                (d[k]*t[v]-d[v]*t[k])*(scale//d[k]))
    return packed,key,mult

data=list(map(stencil,dirs))
print("one-sided stencil lengths and chord denominators:",
      [(list(map(len,S)),m) for S,_,m in data],flush=True)

F=np.array([(0,0,0),(1,0,0),(1,1,0),(2,1,0),(2,1,1),(0,1,1),(0,0,1)])
templates=set()
for T in it.permutations(dirs,3):
    if not dot(T[0],np.cross(T[1],T[2])): continue
    for signs in it.product([-1,1],repeat=3):
        V=(F*np.array(signs))@np.array(T)
        V-=np.array(min(map(tuple,V)))
        templates.add(tuple(sorted(map(tuple,V))))
templates=[np.array(t) for t in sorted(templates)]

for N in (2,4,6,8):
    # The unknown w is density times 1/N. Unit mass (reward 1)
    # here means physical mass J/(6*N^2), J=1/sqrt(2).
    cell=[(t,j) for t in it.combinations_with_replacement(range(N),3)
          for j,V in enumerate(verts)
          if all(t[0]+a<=t[1]+b<=t[2]+c for a,b,c in V)]
    assert len(cell)==N**3
    nc=len(cell); goal=3*N*N//2
    P=np.empty((nc,5),dtype=np.int32)
    rr=[];cc=[];vv=[];rd=[];nproj=0
    for i,(S,key,mult) in enumerate(data):
        keys=[(*key(t),j) for t,j in cell]
        lookup={q:nproj+i for i,q in enumerate(sorted(set(keys)))}
        P[:,i]=[lookup[q] for q in keys]
        nproj+=len(lookup)
        rows={}
        for (x,y,j),col in lookup.items():
            for X,Y,l,w in S[j]:
                q=x+X,y+Y,l
                if q not in rows:
                    rows[q]=len(rd);rd.append(i)
                rr.append(rows[q]);cc.append(col);vv.append(w)
    D=sparse.csc_matrix((vv,(rr,cc)),shape=(len(rd),nproj),dtype=np.int64)
    rd=np.array(rd)
    def incidence(columns):
        ptr=np.r_[0,np.cumsum([len(x) for x in columns])]
        return sparse.csc_matrix((np.ones(ptr[-1],dtype=np.int64),
                                  np.concatenate(columns),ptr),shape=(nproj,len(columns)))
    A0=D@incidence(P)
    mult=np.array([m for _,_,m in data],dtype=np.int64)[rd]
    rhs=mult/np.where(rd==2,math.sqrt(18),1.)
    def solve(A,rewards):
        r=linprog(-rewards,A_ub=A,b_ub=rhs,bounds=(0,None),method="highs")
        assert r.success,r.message
        return -r.fun,r.x,-r.ineqlin.marginals
    val,x,dual=solve(A0,np.ones(nc))
    print("N, rows, goal, singleton:",N,len(rd),goal,val,flush=True)
    # Compare against a certified singleton upper, rounding dual prices up.
    den=10**7
    dualI=np.ceil(np.maximum(dual,0)*den+1e-8).astype(np.int64)
    unit=np.where(rd==2,math.isqrt(den**2//18),den)
    lb=int(min(A0.T@dualI))
    ub=Q(sum(int(a)*int(b)*int(c) for a,b,c in zip(unit+(rd==2),mult,dualI)),den*lb)
    # Attempt exact small-denominator reconstruction of the LP optimum.
    def check(A,x,rewards):
        for qmax in [96,2048,2**16]:
            wx=[Q(float(max(0,w))).limit_denominator(qmax) for w in x]
            if sum(v*int(r) for v,r in zip(wx,rewards))!=goal: continue
            dd=math.lcm(*(v.denominator for v in wx))
            if dd.bit_length()>48: continue
            z=np.array([int(dd*v) for v in wx],dtype=np.int64)
            if int(max(np.asarray(A.sum(axis=1)).ravel()))*int(max(z))>=2**62: continue
            loads=A@z
            if all((18 if i==2 else 1)*int(w)**2 <= (dd*int(m))**2
                   for w,i,m in zip(loads,rd,mult)):
                print("EXACT full benchmark: denominator",dd,"nonzero",
                      np.count_nonzero(z),"motifs",np.count_nonzero(z[nc:]),flush=True)
                print("positive cell/motif coefficients (index,numerator):",
                      [(i,int(w)) for i,w in enumerate(z) if w],flush=True)
                return True
        return False
    if check(A0,x,np.ones(nc)): break
    if val>goal-1e-7:
        # Force slack in the irrational RHS to facilitate exact reconstruction.
        rhs=np.where(rd==2,mult*(math.isqrt(10**8//18)/10000),rhs)
        val,x,dual=solve(A0,np.ones(nc))
        if check(A0,x,np.ones(nc)): break
    grid=np.full((N,N,N,6),-1,dtype=np.int32)
    for i,(t,j) in enumerate(cell): grid[(*t,j)]=i
    base=np.array([t for t,j in cell]); typ=np.array([j for t,j in cell])
    groups=[]
    for T in templates:
        valid=np.all((base+T.min(axis=0)>=0)&(base+T.max(axis=0)<N),axis=1)
        if not valid.any(): continue
        xyz=base[valid,None,:]+T[None,:,:]
        idx=grid[xyz[:,:,0],xyz[:,:,1],xyz[:,:,2],typ[valid,None]]
        idx=idx[np.all(idx>=0,axis=1)]
        if len(idx):
            reps=[np.unique(P[idx[0],d],return_index=True)[1] for d in range(5)]
            groups.append((idx,reps))
    extra=[];used=set();A=A0;rew=np.ones(nc)
    print("seven-point placements:",sum(len(i) for i,_ in groups),flush=True)
    for step in range(8):
        pcost=D.T@dual
        cand=[]
        for g,(idx,reps) in enumerate(groups):
            price=sum(pcost[P[idx[:,r],d]].sum(axis=1) for d,r in enumerate(reps))
            cand.extend((price[k],g,int(k)) for k in np.flatnonzero(price<4-1e-8)
                        if (g,int(k)) not in used)
        if not cand: break
        for _,g,k in sorted(cand)[:64]:
            idx,reps=groups[g]
            extra.append(np.concatenate([P[idx[k,r],d] for d,r in enumerate(reps)]))
            used.add((g,k))
        A=sparse.hstack([A0,D@incidence(extra)],format="csc")
        rew=np.r_[np.ones(nc),np.full(len(extra),4)]
        val,x,dual=solve(A,rew)
        print("  round, mixture, violations:",step,val,len(cand),flush=True)
        if val>=goal-1e-8: break
    if check(A,x,rew): break
    z=np.floor(np.maximum(0,x)*den).astype(np.int64)
    loads=A@z
    fac=min([Q(1)]+[Q(int(m)*int(u),int(w)) for w,m,u in zip(loads,mult,unit)
                      if int(w)>int(m)*int(u)])
    z=np.array([int(fac*int(w)) for w in z],dtype=np.int64)
    assert np.all(A@z<=mult*unit)
    lower=Q(int(rew.astype(np.int64)@z),den)
    print("exact mixture lower, singleton upper, strict gain:",lower,ub,lower>ub,flush=True)
```
