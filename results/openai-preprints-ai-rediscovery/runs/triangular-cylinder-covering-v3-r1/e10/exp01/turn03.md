```python
import itertools, math
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix, csr_matrix

# Near the other opposite-edge matching, rectangular pixels cut across
# its optimal triangular masks. Instead, assign whole closed tetrahedral
# cells to axes, pricing the UNION of their shadows, including overlaps.
# z=(y,t,t+x) lies in 0<=z0<=z1<=z2<=n. The alcoves conform to both
# matching cuts z1=n/2 and z2-z0=n/2.
@lru_cache(None)
def tiles(n):
    out=[]
    for b in itertools.combinations_with_replacement(range(n),3):
        for perm in itertools.permutations(range(3)):
            z=list(b); vs=[tuple(z)]
            for j in perm:
                z[j]+=1; vs.append(tuple(z))
            if all(y<=t<=r for y,t,r in vs):
                out.append([(t,r-t,y) for y,t,r in vs])
    assert len(out)==n**3
    return out

def hull(v):
    pts=sorted(set(v))
    def half(ps):
        h=[]
        for x,y in ps:
            while len(h)>=2:
                (a,b),(c,d)=h[-2:]
                if (c-a)*(y-b)>(d-b)*(x-a): break
                h.pop()
            h.append((x,y))
        return h[:-1]
    return half(pts)+half(pts[::-1])

@lru_cache(None)
def atoms(n,d):
    if d in ('X','Y'):
        h=1
        project=lambda t,x,y:(t,y if d=='X' else x)
    else:
        p,q=d; a,b=F(p)-F(1,2),F(q)+F(1,2)
        h=math.lcm(a.denominator,b.denominator)
        A,B=int(h*a),int(h*b)
        project=lambda t,x,y:(h*x-A*t,h*y-B*t)
    segments=[]; ext={}; critical=set(); areas=[]
    for j,tet in enumerate(tiles(n)):
        poly=hull([project(*v) for v in tet])
        area2=0
        for (x,y),(u,v) in zip(poly,poly[1:]+poly[:1]):
            area2+=x*v-y*u
            critical.update((F(x),F(u)))
            if x==u: continue
            if u<x: x,y,u,v=u,v,x,y
            g=math.gcd(v-y,u-x)
            m,k=(v-y)//g,(u-x)//g
            line=(m,k,k*y-m*x)
            l,r=ext.get(line,(x,u))
            ext[line]=(min(x,l),max(u,r))
            segments.append((x,u,line,1<<j))
        areas.append(F(area2,2*h*h))
    for (l1,(x,u)),(l2,(y,v)) in itertools.combinations(ext.items(),2):
        m,k,b=l1; M,K,B=l2
        den=m*K-M*k
        if den and max(x,y)<min(u,v):
            z=F(B*k-b*K,den)
            if max(x,y)<z<min(u,v): critical.add(z)
    # Exact vertical sweep. On each slab the atom thickness is affine.
    weights=defaultdict(F)
    xs=sorted(critical)
    for l,r in zip(xs,xs[1:]):
        z=(l+r)/2
        toggle=defaultdict(int)
        for x,u,line,bit in segments:
            if x<z<u: toggle[line]^=bit
        ys=sorted(((m*z+b)/k,mask) for (m,k,b),mask in toggle.items() if mask)
        mask=0; last=F(0)
        for y,change in ys:
            if mask: weights[mask]+=(r-l)*(y-last)/(h*h)
            mask^=change; last=y
        assert mask==0
    check=[F(0)]*len(areas)
    for mask,w in weights.items():
        while mask:
            bit=mask&-mask; check[bit.bit_length()-1]+=w; mask-=bit
    assert check==areas
    return weights

def setup(n,dirs):
    N=n**3
    rr=[]; cc=[]; vals=[]; kind=[]; weight=[]
    for j in range(N):
        for i in range(4):
            rr.append(j); cc.append(i*N+j); vals.append(-1)
    row=N
    for i,d in enumerate(('X','Y',*dirs)):
        for mask,w in atoms(n,d).items():
            col=4*N+len(weight)
            weight.append(float(4*w/n**2)); kind.append(i)
            while mask:
                bit=mask&-mask; j=bit.bit_length()-1; mask-=bit
                rr.extend([row,row]); cc.extend([i*N+j,col]); vals.extend([1,-1])
                row+=1
    nv=4*N+len(weight)
    # Last variable rescales the covering RHS for the savings/price LP.
    rr.extend(range(N)); cc.extend([nv]*N); vals.extend([1]*N)
    A=coo_matrix((vals,(rr,cc)),shape=(row,nv+1)).tocsr()
    return A,np.r_[np.zeros(4*N),weight],np.r_[np.full(4*N,-1),kind]

def options(dirs):
    # Unit matched edges with scalar product g. l,r are the scalar
    # products of their midpoint displacement C with those unit edges.
    # Maximize |C| at fixed g,l,r subject to all cross edges <=1.
    ans=[]
    for g in [-.75,-.5,0,.25,.5,.75,.9375]:
        for l,r in itertools.product(np.arange(-4,5)/16,repeat=2):
            c2=.5-max(i*j*g/2+i*l+j*r for i,j in itertools.product((-1,1),repeat=2))
            if c2<=(l*l-2*g*l*r+r*r)/(1-g*g)+1e-10: continue
            L=tuple(math.sqrt(c2+p*p+q*q+2*g*p*q+2*l*p+2*r*q) for p,q in dirs)
            shared=False
            for s in (-1,1):
                centers=[q-s*p for p,q in dirs]
                for k in [-1,1]+[z+e*v for z,v in zip(centers,L) for e in (-1,1)]:
                    if abs(k)<=1+1e-11 and all(abs(z-k)>=v-1e-11 for z,v in zip(centers,L)):
                        shared=True
            if not shared: ans.append((L,(g,l,r)))
    # Larger speeds reduce prices. Test endpoints and several interior
    # points of the sampled Pareto frontier, not all dominated metrics.
    front=[]; best=-1
    for L,metric in sorted(ans,reverse=True):
        if L[1]>best+1e-10:
            front.append((L,metric)); best=L[1]
    return [front[i] for i in sorted(set(np.linspace(0,len(front)-1,min(5,len(front)),dtype=int)))]

def run(n,dirs):
    opts=options(dirs)
    if not opts: return None
    A,w,k=setup(n,dirs)
    best=None
    for L,metric in opts:
        ob=w*((k==2)/L[0]+(k==3)/L[1])
        edge=w*((k==0)|(k==1))
        res=linprog(np.r_[edge,-1.],A_ub=A,b_ub=np.zeros(A.shape[0]),
                    A_eq=csr_matrix(np.r_[ob,0.][None,:]),b_eq=[1.],method='highs')
        assert res.success,res.message
        refund=-res.fun
        if best is None or refund>best[0]: best=(refund,dirs,metric,L,A.shape)
        if refund>1.0000001:
            rhs=-A[:,-1].toarray().ravel()
            ip=milp(edge+ob,integrality=np.ones(len(w)),bounds=Bounds(0,1),
                    constraints=LinearConstraint(A[:,:-1],-np.inf,rhs),
                    options={'time_limit':15.,'mip_rel_gap':1e-8})
            print("actual one-fold ratio",n,dirs,metric,
                  None if ip.x is None else float((edge+ob)@np.rint(ip.x)),ip.status)
    return best

pairs=set()
for h in [1/16,1/8,1/4,1/2]:
    for u,v in [(h,-h),(-h,h),(h,0),(0,h),(h/2,-h),(0,-h)]:
        pairs.add(((.5+h,.5-h),(-.5+u,-.5+v)))
rank=[r for dirs in sorted(pairs) if (r:=run(4,dirs)) is not None]
print("near-matching pairs without shared plane:",len(rank))
for r in sorted(rank,reverse=True)[:12]: print("n=4",r)
for _,dirs,*_ in sorted(rank,reverse=True)[:3]: print("n=6",run(6,dirs))
```
