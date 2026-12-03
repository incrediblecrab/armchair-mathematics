```python
import itertools, math
import numpy as np
from scipy.sparse import coo_matrix, csr_matrix, hstack
from scipy.optimize import linprog

# t in [0,1], raw rectangle [0,1-t] x [0,t]. In centered coordinates
# (X,Y), the plane Y=s*X+k*(t-1/2), s=+-1, |k|<=1, supplies mass
# int min(t,1-t)dt=1/4, using dt times Lebesgue measure on the shorter
# coordinate. Its oblique projection has density 1/|q-s*p-k| in raw
# intercept coordinates. Filter all such certificates, not just k=+-1.
def length(v,g):
    p,q=v
    return math.sqrt((1-abs(g))/2+p*p+q*q+2*g*p*q)
def plane(dirs,g):
    for s in [-1,1]:
        centers=[q-s*p for p,q in dirs]
        rad=[length(v,g) for v in dirs]
        for k in [-1,1]+[z+e*r for z,r in zip(centers,rad) for e in [-1,1]]:
            if abs(k)<=1+1e-11 and all(abs(z-k)>=r-1e-11 for z,r in zip(centers,rad)):
                return True
    return False

def hull(pts):
    pts=sorted(set(pts))
    def half(ps):
        h=[]
        for x,y in ps:
            while len(h)>=2:
                (a,b),(c,d)=h[-2:]
                if (c-a)*(y-b)-(d-b)*(x-a)>0: break
                h.pop()
            h.append((x,y))
        return h[:-1]
    return half(pts)+half(pts[::-1])

def clipped_price(poly,box):
    for j,c,sgn in [(0,box[0],1),(0,box[1],-1),(1,box[2],1),(1,box[3],-1)]:
        out=[]
        for a,b in zip(poly,poly[1:]+poly[:1]):
            u,v=(a[j]-c)*sgn,(b[j]-c)*sgn
            if u>=0: out.append(a)
            if (u>0>v) or (v>0>u):
                h=u/(u-v)
                out.append(tuple(x+h*(y-x) for x,y in zip(a,b)))
        poly=out
    return abs(sum(x*v-y*u for (x,y),(u,v) in zip(poly,poly[1:]+poly[:1])))/2

def make(dirs,n,stride,phase):
    # Clip every pixel to the actual oblique shadow before pricing it.
    # Pixel boundaries are anchored at the middle section, with a possible
    # half-grid phase shift for the second mask. For fast masks we can
    # elongate the pixels in x independently of the grid spacing in y.
    hx,hy=stride/n,1/n
    vel=[(p-.5,q+.5) for p,q in dirs]
    offsets=[(0.,0.),(phase*hx,phase*hy)]
    polys=[hull([(x-a*(t-.5),y-b*(t-.5)) for t,x,y in
                 [(0,0,0),(0,1,0),(1,0,0),(1,0,1)]]) for a,b in vel]
    ends=[lambda t:1-t,lambda t:t]
    events={0.,.5,1.}
    lines=[]
    for j,h in enumerate([hx,hy]):
        ls=[(0.,0.),((-1.,1.)[j],.5)] # coordinate = slope*(t-.5)+intercept
        for pol,v,off in zip(polys,vel,offsets):
            vals=[(z[j]-off[j])/h for z in pol]
            ls += [(v[j],k*h+off[j]) for k in range(math.ceil(min(vals)-1e-10),
                                                      math.floor(max(vals)+1e-10)+1)]
        ls=sorted(set(ls))
        for (a,b),(c,d) in itertools.combinations(ls,2):
            if a==c: continue
            t=.5+(d-b)/(a-c)
            pos=a*(t-.5)+b
            if 0<t<1 and -1e-11<=pos<=ends[j](t)+1e-11:
                events.add(round(t,12))
        lines.append(ls)
    events=sorted(events)
    edge=[]; ob=[{},{}]; rr=[]; cc=[]; kinds=[]; w=[]
    def new(s,c):
        kinds.append(s); w.append(c)
        return len(w)-1
    for lo,hi in zip(events,events[1:]):
        if hi-lo<1e-11: continue
        t=(lo+hi)/2
        spans=[]
        for j in [0,1]:
            end=ends[j](t)
            cuts={0.,round(end,12)}
            for a,b in lines[j]:
                pos=a*(t-.5)+b
                if 1e-11<pos<end-1e-11: cuts.add(round(pos,12))
            cuts=sorted(cuts)
            spans.append([(new(0,(v-u)*(hi-lo)),(u+v)/2) for u,v in zip(cuts,cuts[1:])])
        for (i,x),(j,y) in itertools.product(*spans):
            ids=[i,j]
            for d,((a,b),(ox,oy)) in enumerate(zip(vel,offsets)):
                k=math.floor((x-a*(t-.5)-ox)/hx)
                l=math.floor((y-b*(t-.5)-oy)/hy)
                if (k,l) not in ob[d]:
                    box=(k*hx+ox,(k+1)*hx+ox,l*hy+oy,(l+1)*hy+oy)
                    ar=clipped_price(polys[d],box)
                    assert ar>1e-13,(d,k,l,ar)
                    ob[d][k,l]=new(d+1,ar)
                ids.append(ob[d][k,l])
            row=len(cc)//4
            rr.extend([row]*4); cc.extend(ids)
    M=coo_matrix((np.ones(len(cc)),(rr,cc)),shape=(len(cc)//4,len(w))).tocsr()
    return M,np.array(kinds),np.array(w)

def maxrefund(M,k,w,dirs,g):
    # Charnes-Cooper normalization: oblique spend=1. The final variable
    # scales the RHS. Variables above the scaled RHS can be clipped;
    # doing so cannot decrease a positive saving/price ratio.
    obl=w*np.choose(k,[0,1/length(dirs[0],g),1/length(dirs[1],g)])
    A=hstack([-M,csr_matrix(np.ones((M.shape[0],1)))],format='csr')
    res=linprog(np.r_[w*(k==0),-.25],A_ub=A,b_ub=np.zeros(M.shape[0]),
                A_eq=csr_matrix(np.r_[obl,0.][None,:]),b_eq=[1.],method='highs')
    assert res.success,res.message
    return -res.fun

pairs=[
    ((.5,0),(-.5,0)), ((1,0),(-1,0)), ((2,0),(-2,0)), ((4,0),(-4,0)),
    ((1,.125),(-1,-.125)), ((2,.125),(-2,-.125)), ((2,.125),(-2,.125)),
    ((2,.25),(-1,-.125)), ((1,.25),(-1,.25)), ((1,.375),(-.75,-.125)),
    ((1,.5),(-1,.5)), ((1,.5),(-1,-.5)), ((1.5,.5),(-1.5,1)),
    ((2,.125),(-.375,-1.5)), ((1,.25),(-.25,-1)), ((3,.125),(-1,-.5)),
]
rank=[]
for dirs in pairs:
    gs=[g for g in [-.75,0.,.75] if not plane(dirs,g)]
    if not gs: continue
    for stride,phase in [(1,0.),(2,.5)]:
        M,k,w=make(dirs,6,stride,phase)
        for g in gs:
            r=maxrefund(M,k,w,dirs,g)
            rank.append((r,dirs,g,stride,phase,M.shape))
print("Runs:",len(rank),"top fractional edge savings / true clipped oblique cost:")
for r,*rest in sorted(rank,reverse=True)[:20]:
    print(round(r,9),*rest)
```
