```python
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
from math import lcm, sqrt
import networkx as nx

# Physical height is sqrt(2)*z. Slice intervals are [-(k+z),k+z]
# and [-(k-z),k-z]. Divide all physical costs by sqrt(2).
# A tile (a,b,p,q) is [a+p*z,a+1+p*z] x [b+q*z,b+1+q*z].
def cut_integral(k, tiles):
    k = F(k)
    tiles = [tuple(map(F, t)) for t in tiles]
    xl, xr, yl, yr = (-k,-1),(k,1),(-k,1),(k,-1)
    X = {xl,xr}
    Y = {yl,yr}
    for a,b,p,q in tiles:
        X.update(((a,p),(a+1,p)))
        Y.update(((b,q),(b+1,q)))
    ev = {-k,k}
    for lines in (X,Y):
        for (u,p),(v,q) in combinations(lines,2):
            if p != q:
                s = F(v-u,p-q)
                if -k < s < k:
                    ev.add(s)
    ev = sorted(ev)
    def val(line,s):
        return line[0]+line[1]*s
    def dims(lines,lo,hi,s):
        v = sorted(lines,key=lambda l: val(l,s))
        left,right = v.index(lo),v.index(hi)
        return ([(v[i+1][0]-v[i][0],v[i+1][1]-v[i][1])
                 for i in range(left,right)],
                {l:min(right,max(left,j))-left for j,l in enumerate(v)})
    total = F(0)
    extra_kinks = 0
    for A,B in zip(ev,ev[1:]):
        mid=(A+B)/2
        w,ix=dims(X,xl,xr,mid)
        h,iy=dims(Y,yl,yr,mid)
        nr,nc=len(w),len(h)
        uncovered=[(1<<nc)-1 for _ in w]
        for a,b,p,q in tiles:
            i,j=iy[b,q],iy[b+1,q]
            mask=((1<<j)-(1<<i))
            for r in range(ix[a,p],ix[a+1,p]):
                uncovered[r] &= ~mask
        if not any(uncovered):
            continue
        @lru_cache(None)
        def opt(z):
            lens=[val(l,z) for l in w+h]
            den=lcm(*(x.denominator for x in lens))
            cap=[int(x*den) for x in lens]
            big=1+sum(cap)
            g=nx.DiGraph()
            for r in range(nr):
                g.add_edge(-1,r,capacity=cap[r])
                bits=uncovered[r]
                while bits:
                    bit=bits&-bits
                    g.add_edge(r,nr+bit.bit_length()-1,capacity=big)
                    bits-=bit
            for c in range(nc):
                g.add_edge(nr+c,-2,capacity=cap[nr+c])
            _,(S,T)=nx.minimum_cut(g,-1,-2)
            sel=[w[r] for r in range(nr) if r in T]
            sel += [h[c] for c in range(nc) if nr+c in S]
            return tuple(sum((l[i] for l in sel),F(0)) for i in (0,1))
        def integ(a,b,L,R):
            nonlocal extra_kinks
            va,vb=val(L,a),val(R,b)
            if val(L,b)==vb or val(R,a)==va:
                return (b-a)*(va+vb)/2
            s=(R[0]-L[0])/(L[1]-R[1])
            assert a<s<b
            M=opt(s)
            vm=val(M,s)
            if vm==val(L,s):
                extra_kinks+=1
                return ((s-a)*(va+vm)+(b-s)*(vm+vb))/2
            return integ(a,s,L,M)+integ(s,b,M,R)
        total+=integ(A,B,opt(A),opt(B))
    return total,len(ev)-1,extra_kinks

def staircase(n,gap,speed):
    k=F(n,2)
    return [(i-k,j-k,d*speed,d*speed)
            for i in range(n) for j in range(n) for d in (-1,1)
            if d*(i-j)>=gap]

assert cut_integral(2,[])[0]==8
assert cut_integral(F(1,2),[(F(-1,2),F(-1,2),0,0)])[0]==F(1,4)
for n in (2,4,8):
    for speed in (F(1),F(5,4),F(3,2)):
        for gap in (0,1):
            t=staircase(n,gap,speed)
            edge,slabs,kinks=cut_integral(F(n,2),t)
            ratio=2*(float(edge)+len(t)/sqrt(2+2*speed**2))/n**2
            print(f"n={n} v={speed} gap={gap} N={len(t)} "
                  f"edge={edge} ratio={ratio:.8f} slabs={slabs} cut_kinks={kinks}")
```
