```python
from functools import lru_cache
from itertools import product, permutations
from math import comb, prod

e1,e2,e3,u,e5 = [tuple(int(i==j) for j in range(5)) for i in range(5)]
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def axpy(x,k,y): return tuple(a+k*b for a,b in zip(x,y))
P = [(0,)*5,e1,e2,e3,u,e5,sub(u,e1),sub(u,e2),sub(u,e3),sub(u,e5),
     axpy(e5,8,e3),axpy(sub(u,e5),-8,e3)]
m = (54,63,63,63,63,47,63,63,63,47,23,23)
assert sum(m)==635
fibers={}
for i,(x,y,z,v,w) in enumerate(P):
    fibers.setdefault(((x+y)%64,v%64,w%64),[]).append(i)
assert sorted(map(len,fibers.values()))==[2]*6
print("labels",P,"multiplicities",m,"fibers",list(fibers.values()))

# Five positive/negative pairs. For each, r is the negative-label count
# and r+d the positive-label count. The two remaining labels have counts a,b.
pairs=((0,4),(1,6),(2,7),(3,8),(5,9))
def bounds(i,d):
    p,n=pairs[i]
    return max(0,-d),min(m[n],m[p]-d)

# Exact convolution by Kronecker substitution. Even the product of all
# coefficients summed together is at most 2^635, so no digit carries.
BITS=640
MASK=(1<<BITS)-1
@lru_cache(None)
def poly(i,d):
    p,n=pairs[i]
    lo,hi=bounds(i,d)
    return sum((comb(m[n],r)*comb(m[p],r+d))<<(BITS*r)
               for r in range(lo,hi+1))
fixed=poly(1,0)*poly(2,0)

def indexed(J):
    total=0
    best=None
    for delta in range(-23,24):  # b-a
        for d3 in range(-63,64):
            if (d3-8*delta)%64: continue
            for d5 in range(-47,48):
                if (d5-delta)%64: continue
                common=fixed*poly(3,d3)*poly(4,d5)
                for h in range(J//64+1):  # e4-coordinate = 64 h
                    d0=J-128*h+delta-d3-d5
                    if not -63<=d0<=54: continue
                    ds=(d0,0,0,d3,d5)
                    pol=common*poly(0,d0)
                    for a in range(max(0,-delta),min(23,23-delta)+1):
                        b=a+delta
                        s=64*h-b
                        if s<0: continue
                        w=(pol>>(BITS*s))&MASK
                        if not w: continue
                        total+=w*comb(23,a)*comb(23,b)
                        if best is not None and best[0]<=6: continue
                        low,hi=zip(*(bounds(i,d) for i,d in enumerate(ds)))
                        for order in [(0,1,2,3,4),(1,2,3,4,0)]:
                            r=list(low)
                            remain=s-sum(r)
                            for i in order:
                                k=min(hi[i]-r[i],remain)
                                r[i]+=k;remain-=k
                            assert remain==0
                            x=[0]*10+[a,b]
                            for i,(p,n) in enumerate(pairs):
                                x[n]=r[i];x[p]=r[i]+ds[i]
                            obj=(sum(t>0 for t in x),tuple(x))
                            if best is None or obj<best: best=obj
    print("full indexed F(%d,0) ="%J,total)
    if best is not None:
        x=best[1]
        sig=tuple(sum(t*g[j] for t,g in zip(x,P)) for j in range(5))
        assert sum(x)==J and all(0<=t<=v for t,v in zip(x,m)) and all(v%64==0 for v in sig)
        print("witness",x,"integer sum",sig,"indexed contribution",
              prod(comb(n,k) for n,k in zip(m,x)))
    return total
assert indexed(64)==0
assert indexed(320)>0
```
