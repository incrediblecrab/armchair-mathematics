```python
from fractions import Fraction as F
from collections import defaultdict
from itertools import product
from math import gcd, lcm, isqrt
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

# Inner raster overlay: each rectangle counted for a cell is ENTIRELY inside
# its projected polygon. Thus a saturating integer flow certifies a lower
# bound for the actual cell-assignment problem, without a floating LP.
def hull(ps):
    ps=sorted(set(ps))
    def half(seq):
        s=[]
        for x,y in seq:
            while len(s)>=2:
                (a,b),(c,d)=s[-2:]
                if (c-a)*(y-b)>(d-b)*(x-a): break
                s.pop()
            s.append((x,y))
        return s
    return half(ps)[:-1]+half(reversed(ps))[:-1]

def ceildiv(a,b): return -((-a)//b)
def inner(nt,n,p,q,H,Q=2**20):
    D=lcm(2*n*nt,nt*p.denominator,nt*q.denominator)
    strips=defaultdict(list)
    for i,j,k in product(range(nt),range(n),range(n)):
        ps=hull([((nt-t)*(2*r-n)*(D//(2*n*nt))-t*int(p*D/nt),
                  t*(2*s-n)*(D//(2*n*nt))-t*int(q*D/nt))
                 for t,r,s in product((i,i+1),(j,j+1),(k,k+1))])
        edges=[(X-x,Y-y,x,y) for (x,y),(X,Y) in zip(ps,ps[1:]+ps[:1])]
        bit=1<<((i*n+j)*n+k)
        for h in range(ceildiv(min(y for x,y in ps)*H,D),max(y for x,y in ps)*H//D):
            left=ceildiv(min(x for x,y in ps)*Q,D)
            right=max(x for x,y in ps)*Q//D
            for dx,dy,x,y in edges:
                b=dx*(D*(h+int(dx<0))-H*y)+dy*H*x
                if dy>0: right=min(right,(Q*b)//(dy*D*H))
                if dy<0: left=max(left,ceildiv(Q*b,dy*D*H))
                if dy==0 and b<0: right=left;break
            if left<right:
                strips[h].extend(((left,bit),(right,bit)))
    atoms=defaultdict(int)
    for ev in strips.values():
        mask=prev=0
        for x,b in sorted(ev):
            if mask and x>prev: atoms[mask]+=x-prev
            mask^=b;prev=x
        assert mask==0
    return atoms,Q*H

def test(nt,n,p,q,H,targets):
    at,den=inner(nt,n,p,q,H)
    length2=F(1,2)+p*p+q*q
    N=2**20; lsq=length2*N*N
    b=isqrt(lsq.numerator//lsq.denominator)
    upper=b+int(b*b<lsq)
    # d_ijk = (2*min(i,nt-1-i)+1)/(2*nt^2*n^2). The projections
    # along u and v carry these demands by their individual fractional bins.
    unit=2*nt*nt*n*n; scale=unit*ceildiv(2**27,unit)
    demand=[(2*min(i,nt-1-i)+1)*(scale//unit)
            for i,j,k in product(range(nt),range(n),range(n))]
    total=sum(demand);assert total*4==scale
    m=len(demand); S=m+len(at); T=S+1
    R=[S]*m; C=list(range(m)); V=demand[:]
    for j,mask in enumerate(at):
        while mask:
            z=mask&-mask;mask^=z
            R.append(z.bit_length()-1);C.append(m+j);V.append(total)
    R+=list(range(m,S));C+=[T]*len(at)
    ans=[]
    for target in targets:
        caps=[min(total,(v*scale*N*target.denominator)//(den*upper*target.numerator))
              for v in at.values()]
        G=coo_matrix((np.array(V+caps,np.int64),(R,C)),shape=(T+1,T+1)).tocsr()
        f=maximum_flow(G,S,T)
        if f.flow_value==total: ans.append(str(target))
        else:
            residual=G-f.flow;residual.eliminate_zeros()
            reach=breadth_first_order(residual,S,directed=True,return_predecessors=False)
            ix=[int(i) for i in reach if i<m];mask=sum(1<<i for i in ix)
            ratio=F(sum(v for a,v in at.items() if mask&a)*scale,den*sum(demand[i] for i in ix))
            ans.append(('inner cut',len(ix),round(float(ratio)/float(length2)**.5,5)))
            break
    return len(at),ans

h=F(1,2)
slopes=[(h,h),(F(17,32),F(15,32)),(F(5,8),F(3,8)),
        (F(3,8),F(3,8)),(F(5,8),F(5,8)),(F(7,8),F(1,8))]
for nt,n,H in [(4,3,192),(8,4,256),(8,6,384),(8,8,512),(12,10,480)]:
    for p,q in slopes:
        print('mesh',(nt,n,n),'slope',str(p),str(q),'atom count, certified factors',
              test(nt,n,p,q,H,[F(1),F(17,16),F(9,8),F(5,4)]),flush=True)
```
