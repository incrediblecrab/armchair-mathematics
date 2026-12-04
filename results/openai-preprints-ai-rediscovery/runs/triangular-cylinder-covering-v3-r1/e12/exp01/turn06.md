```python
from itertools import product, combinations
from collections import defaultdict
from math import hypot, sqrt
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

# Seek one dual certificate for many menus at once.  On the transverse
# half-by-half grid, sign symmetry suggests one fourth of the unswitched
# t-slab cost per quadrant. For each axis independently, Hall's inequalities
# say exactly whether these masses can be charged to disjoint projected area.
def cells(nt):
    out, mass = [], []
    for j,k,l in product(range(nt),range(2),range(2)):
        a,b = j/nt,(j+1)/nt
        out.append(np.array([(t,(1-t)*(x/2-.5),t*(y/2-.5))
                             for t,x,y in product((a,b),(k,k+1),(l,l+1))]))
        mass.append((b-a)*min((a+b)/2,1-(a+b)/2)/4)
    assert abs(sum(mass)-.25)<1e-12
    return out,np.array(mass)

def hull(ps):
    ps=sorted(set(map(tuple,np.round(ps,12))))
    def half(seq):
        a=[]
        for x,y in seq:
            while len(a)>=2:
                (l,d),(r,u)=a[-2:]
                if (r-l)*(y-d)-(u-d)*(x-l)>1e-12: break
                a.pop()
            a.append((x,y))
        return a
    return half(ps)[:-1]+half(reversed(ps))[:-1]

def overlay(cs,p,q):
    lines=defaultdict(list); breaks=set(); direct=[]
    for i,cell in enumerate(cs):
        t,x,y=cell.T
        ps=hull(np.column_stack((x-p*t,y-q*t)))
        twice=0.
        for (l,d),(r,u) in zip(ps,ps[1:]+ps[:1]):
            twice+=l*u-r*d
            breaks.update((l,r))
            if abs(r-l)<1e-11: continue
            m=(u-d)/(r-l)
            lines[round(m,10),round(d-m*l,10)].append((min(l,r),max(l,r),1<<i))
        direct.append(twice/2)
    seg=[(m,b,min(e[0] for e in es),max(e[1] for e in es))
         for (m,b),es in lines.items()]
    for (m,b,l,r),(M,B,L,R) in combinations(seg,2):
        if abs(m-M)<1e-10: continue
        x=(B-b)/(m-M)
        if max(l,L)<x<min(r,R): breaks.add(round(x,11))
    breaks=sorted(breaks); at=defaultdict(float)
    for l,r in zip(breaks,breaks[1:]):
        if r-l<1e-11: continue
        x=(l+r)/2; events=[]
        for (m,b),es in lines.items():
            flip=0
            for L,R,bit in es:
                if L<x<R: flip^=bit
            if flip: events.append((m*x+b,flip))
        mask=0; prev=0.
        for y,flip in sorted(events):
            if mask: at[mask]+=(r-l)*(y-prev)
            prev=y; mask^=flip
        assert mask==0
    assert max(abs(sum(a for m,a in at.items() if m>>i&1)-d)
               for i,d in enumerate(direct))<1e-8
    w=1/hypot(sqrt(.5),hypot(p,q))
    return [(m,w*a) for m,a in at.items() if a>1e-13]

def hall(at,ds):
    # Minimum projected union cost / prescribed mass over nonempty subsets,
    # by Dinkelbach updates. Integer flow is used only to select the cut;
    # ratios of the selected masks are recomputed from unrounded atoms.
    n=len(ds); source=n+len(at); sink=source+1
    row=list(range(0)); col=[]; caps=[]
    scale=10**8
    for j,(mask,price) in enumerate(at):
        v=n+j; row.append(v); col.append(sink); caps.append(round(price*scale))
        while mask:
            b=mask&-mask; mask^=b
            row.append(b.bit_length()-1); col.append(v); caps.append(2*scale)
    row+= [source]*n; col+=list(range(n))
    mask=(1<<n)-1
    ratio=sum(a for _,a in at)/sum(ds)
    for _ in range(60):
        graph=coo_matrix((np.array(caps+list(np.rint(scale*(ratio+2e-6)*ds)),dtype=np.int64),
                          (row,col)),shape=(sink+1,sink+1)).tocsr()
        f=maximum_flow(graph,source,sink)
        residual=graph-f.flow; residual.eliminate_zeros()
        reach=breadth_first_order(residual,source,directed=True,return_predecessors=False)
        ix=[int(i) for i in reach if i<n]
        if not ix: break
        newmask=sum(1<<i for i in ix)
        r=sum(v for m,v in at if m&newmask)/sum(ds[ix])
        if r>=ratio-1e-9: break
        ratio,mask=r,newmask
    return ratio,mask

# Reflections of x,y, and interchange of the two opposite edges (t -> 1-t)
# preserve these particular prices and demands. Only the sorted magnitudes
# of the two slope coordinates need testing, regardless of which axis tilts.
pq=[(.5,.5),(.53125,.46875),(.625,.375),(.875,.125),
    (.375,.375),(.625,.625),(.75,.5),(.5,.25),(.5,0.),(.25,.25),
    (0.,0.),(1.,.25),(1.5,.75),(2.,1.),(4.,4.)]
for nt in (2,4,8,12):
    cs,ds=cells(nt)
    results=[(hall(overlay(cs,p,q),ds),p,q) for p,q in pq]
    print('slabs',nt,'single-axis Hall ratios',
          [(p,q,round(r,8)) for (r,m),p,q in results],flush=True)
    (r,m),p,q=min(results)
    print('worst selected quadrants by slab:',
          [format((m>>(4*i))&15,'04b') for i in range(nt)],flush=True)
```
