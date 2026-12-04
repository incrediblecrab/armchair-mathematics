```python
from math import isqrt
from functools import lru_cache
from collections import Counter

# Refine turn 6's residual superset. Matching edges may join private
# leaves on either side. c = clique size; i=q-c matching edges miss the
# clique; j further edges have exactly one endpoint in it, 0<=j<=c.
D = 1 << 16
D2 = D*D
target = 16*D2//25

@lru_cache(None)
def wt(k):
    return isqrt(D2//max(k,1))

@lru_cache(None)
def scaledroot(k):
    return isqrt(k*D2)

def run(q,c):
    i=q-c
    f, g, t = wt(c+1), wt(c), wt(2)
    inner = []
    for j in range(c+1):
        u=c-j
        inner.append(j*(j-1)*wt((c+1)**2)//2
                     +u*(u-1)*wt(c*c)//2+j*u*wt(c*(c+1)))
    # Exact clique weight decreases with j; only the lower endpoint
    # computed at the largest possible j is needed.
    def cheapest(n,j,twos):
        # Greedily fill n slots at the smallest admissible weights.
        # At most j have weight f, c in total have weight f or g,
        # and at most twos additional slots have weight t.
        n=max(0,n)
        a=min(n,j); n-=a
        b=min(n,c-j); n-=b
        e=min(n,twos)
        return a*f+b*g+e*t+(n-e)*D

    stack=[(1,3000,0,410,0,410,0,c)]
    count=bad=0
    ext=[0,0,0,0]
    while stack:
        xl,xh,yl,yh,sl,sh,jl,jh=stack.pop()
        xl=max(xl,yl,sl); yl=max(yl,sl); yh=min(yh,xh)
        sh=min(sh,yh,(xh+yh-c-2*i-jl)//2)
        jh=min(jh,xh+yh-2*sl-c-2*i)
        xl=max(xl,c+2*i+jl+2*sl-yh)
        yl=max(yl,c+2*i+jl+2*sl-xh)
        if xl>xh or yl>yh or sl>sh or jl>jh: continue
        count+=1
        # Both hubs have at least sl shared incidences. Use weights 1/sqrt(d)
        # on the leaf ends first, then the worst allowed hub denominators.
        twos=2*i+jh
        allw=2*sl*t+cheapest(max(xl+yl-2*sl,c+2*i+jl),jh,twos+2*(sh-sl))
        sw=sl*t+cheapest(yl-sl,jh,twos+sh-sl)
        lw=sl*t+cheapest(xl-sl,jh,twos+sh-sl)
        A,B=wt(xh+1),wt(yh+1)
        R=(max(A*allw+(B-A)*sw,A*lw+B*sw)//D
           +inner[jh]+i*(D//2)+jl*wt(2*(c+1)))
        # The base incidence singular value squared is increasing in
        # each of x,y,s. The discriminant separately needs its own bound.
        disc=scaledroot(max(0,xl-yh)**2+4*sl*sl)
        sig2=((xl+yl)*D2+D*scaledroot((xl-yl)**2+4*sl*sl))//2
        sig=isqrt(sig2)
        penalty=c*(c-1)+2*(i+jh+1)
        F1=R*R+(sl-2*(xh+yh)-penalty)*D2+D*disc
        if F1>target: continue

        # Removing the clique reduces BB^t by at most cI. In the
        # remainder the hub edge and leaf matching have joint norm <=1.
        # Alternatively retain the large hub and nonclique leaves only,
        # deleting one endpoint from every remaining same-side match;
        # this leaves an induced star of degree at least x-c-i.
        minus=max(0,isqrt(max(0,sig2-c*D2))-2*D,
                  scaledroot(max(0,xl-c-i))-D)
        plus=max(c*D,sig+D)
        F2=R*R+minus*minus+plus*plus-(3*(xh+yh)-sl+2+penalty)*D2
        if F2>target: continue

        # Stop on small boxes, not on single graphs. All unscreened
        # profiles will be contained in the printed coordinate maxima.
        widths=(xh-xl,yh-yl,sh-sl,jh-jl)
        scores=(widths[0]//8,widths[1]//4,widths[2]//4,widths[3]//3)
        if max(scores)==0:
            bad+=1
            ext=[max(v,w) for v,w in zip(ext,(xh,yh,sh,jh))]
            continue
        axis=max(range(4),key=scores.__getitem__)
        bounds=[xl,xh,yl,yh,sl,sh,jl,jh]
        l,r=2*axis,2*axis+1
        mid=(bounds[l]+bounds[r])//2
        old=bounds[r]; bounds[r]=mid
        stack.append(tuple(bounds))
        bounds[l]=mid+1; bounds[r]=old
        stack.append(tuple(bounds))
    return count,bad,ext

visits=0
remaining={}
for q in range(2,58):
    for c in range(2,q+1):
        k,b,e=run(q,c)
        visits+=k
        if b: remaining[q,c]=(b,*e)
print("boxes visited:",visits,"residual (q,c) pairs:",len(remaining))
print("for each q: (q, surviving c, max x, max y, max s, max j)")
for q in sorted({q for q,c in remaining}):
    cs=[c for Q,c in remaining if q==Q]
    print(q,cs,*[max(remaining[q,c][z] for c in cs) for z in range(1,5)])
```
