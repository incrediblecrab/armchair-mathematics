```python
from functools import cache
from itertools import product
from math import comb
from collections import Counter

def basis(q):
    @cache
    def gaussian(a,b):
        if b < 0 or b > a:
            return 0
        if b == 0 or b == a:
            return 1
        return gaussian(a-1,b-1) + q**b*gaussian(a-1,b)

    # Coordinates are the connector flat and outer uniform flat.
    # Their shared point must belong to both or neither.
    hasC = lambda j: j in (1,4)
    hasU = lambda k: k in (1,3)
    JK = [(j,k) for j,k in product(range(5),range(4))
          if (j in (2,4)) == hasU(k)]
    offset = {(j,k):(0,1,1,1,2)[j]+(0,1,1,2)[k]-hasC(j)-hasU(k)
              for j,k in JK}
    L = [[(-1)**i*comb(d-i,i) for i in range(d//2+1)] for d in range(10)]

    def corner(m,t,kernel):
        def sub(s,u,top,multiple,num):
            if s == 0 or s == u:
                return 1
            if u == top:
                return num if s == multiple else 1
            return 0
        down = {}
        for j,k in JK:
            down[j,k] = []
            for v,w in JK:
                n = sub(v,j,4,3,t)*sub(w,k,3,2,m)
                if n:
                    down[j,k].append((v,w,n))

        @cache
        def walk(path,a,j,k,last=False):
            e,_ = path[-1]
            r = e+a+offset[j,k]
            if r == 0:
                assert path == ((0,False),)
                return (1,)
            out = [0]*((r-last)//2+1)
            for prev in ((path,path[:-1]) if len(path)>1 else (path,)):
                f,eligible = prev[-1]
                for b in range(a+1):
                    total = gaussian(a,b)*q**((a-b)*f)
                    hit = 0
                    if hasC(j):
                        if kernel:
                            hit = gaussian(a-1,b-1)*q**((a-b)*f)
                        elif eligible:
                            hit = gaussian(a,b)*q**((a-b)*(f-1))
                    assert 0 <= hit <= total
                    for v,w,n in down[j,k]:
                        count = n*(hit if hasC(v) else total-hit)
                        if count == 0:
                            continue
                        d = r-f-b-offset[v,w]
                        if d == 0:
                            assert (prev,b,v,w) == (path,a,j,k)
                            continue
                        assert d>0
                        p = walk(prev,b,v,w)
                        scale = (1 if d%2 else -1)*count
                        for h,c in enumerate(p):
                            for i,u in enumerate(L[d-last]):
                                out[h+i] += scale*c*u
            return tuple(out)

        result = {}
        for mid in ((),(1,),(2,),(1,2)):
            for cut in ([len(mid)] if kernel else range(len(mid)+1)):
                path = ((0,False),)+tuple((f,i>=cut) for i,f in enumerate(mid))+((3,True),)
                result[mid,cut] = walk(path,4,4,3,True)
        walk.cache_clear()
        return result

    return {(m,t,k):corner(m,t,k) for m,t,k in product((1,2),(0,1),(False,True))}

def rows(T,kernel,base,n,l,I,D):
    # base=1 for the starting triangle, 0 for an increment.
    if kernel:
        ws = {((),0):base, ((1,),1):n, ((2,),1):l, ((1,2),2):I}
    else:
        ws = {((),0):base, ((1,),0):base, ((1,),1):n-base,
              ((2,),0):D, ((2,),1):l-D, ((1,2),0):D,
              ((1,2),1):n-base, ((1,2),2):I-D-(n-base)}
    assert min(ws.values())>=0
    def g(m,t):
        table=T[m,t,kernel]
        return tuple(sum(w*table[h][i] for h,w in ws.items()) for i in range(5))
    a,b,c,d = g(1,0),g(2,0),g(1,1),g(2,1)
    return (a,tuple(y-x for x,y in zip(a,b)),tuple(y-x for x,y in zip(a,c)),
            tuple(w-x-y+z for w,x,y,z in zip(a,b,c,d)))

def margins(g,q):
    def at(a,b):
        return sum(c*(-a)**i*b**(4-i) for i,c in enumerate(g))
    return (g[4],-at(q,1),at(q,q+2),-at(1,10),g[0])

def experiments(q):
    T=basis(q)
    result={}
    for kernel in (True,False):
        specs=[("triangle",1,3,3,6,2)]
        if kernel:
            vertices=[(2,0,0),(0,2,0),(q+1,0,0),(0,q+1,0)]
        else:
            # Through a new point let s lines contain just one old point
            # and h contain >=2. D increases precisely if the line to
            # the old mark is one of the s lines.
            vertices=[(2,0,1),(1,1,1),(q+1,0,1),(1,q,1),
                      (1,1,0),(0,2,0),(q,1,0),(0,q+1,0)]
        for idx,(s,h,delta) in enumerate(vertices):
            specs.append((str(idx),0,1,s,2*s+h,delta))
        for name,base,n,l,I,D in specs:
            R=rows(T,kernel,base,n,l,I,D)
            if q==2 and base and not kernel:
                assert R[3]==(262144,17556992,133528764,170836632,19996020)
            for u,g in enumerate(R):
                for v,c in enumerate(margins(g,q)):
                    result[kernel,name,u,v]=c
    return result

# A Gaussian/lift factor has degree <= (a-b)(b+f), f<=3.
# Over an entire descending chain these bounds sum to <=
# sum_{b=0}^3 (b+3)=18. Vertex weights have degree <=1, cleared
# cuts add <=4. Hence all 280 margins have degree <=23 in q.
bound=23
samples=[experiments(q) for q in range(2,2+bound+1)]
extra=experiments(37)
issues=[]
summary={}
checkpoints={}
for key in samples[0]:
    vals=[row[key] for row in samples]
    delta=[]
    while vals:
        delta.append(vals[0])
        vals=[b-a for a,b in zip(vals,vals[1:])]
    assert sum(c*comb(35,k) for k,c in enumerate(delta))==extra[key]
    deg=max((k for k,c in enumerate(delta) if c),default=-1)
    kernel,name,u,v=key
    group=("kernel" if kernel else "projected","triangle" if name=="triangle" else "increment")
    s=summary.setdefault(group,dict(polys=0,nonzero=0,max_degree=-1,smallest_at_2=None,
                                    smallest_nonzero_difference=None,negative_differences=0))
    s["polys"]+=1
    s["nonzero"]+=deg>=0
    s["max_degree"]=max(s["max_degree"],deg)
    s["smallest_at_2"]=delta[0] if s["smallest_at_2"] is None else min(s["smallest_at_2"],delta[0])
    nz=[abs(c) for c in delta if c]
    if nz:
        a=s["smallest_nonzero_difference"]
        s["smallest_nonzero_difference"]=min(nz) if a is None else min(a,min(nz))
    s["negative_differences"]+=sum(c<0 for c in delta)
    if min(delta)<0 or (name=="triangle" and delta[0]<=0):
        issues.append((key,deg,delta[0],[(i,c) for i,c in enumerate(delta) if c<0][:3],
                       min(row[key] for row in samples),extra[key]))
    if (u,v)==(3,2) and name in ("triangle","0","7"):
        checkpoints[key]=(deg,delta[0],delta[deg] if deg>=0 else 0)
print("groups",summary)
print("issues",len(issues),issues[:20])
print("spot checks (degree, constant, last forward difference)",checkpoints)
```
