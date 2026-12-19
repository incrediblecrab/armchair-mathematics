```python
from fractions import Fraction as F
from functools import cache
from time import monotonic

def times_D(p, x):
    s = x[:]
    for v in range(len(p)-1, 0, -1):
        s[p[v]] += s[v]
    y = [sum(s[1:])]
    for v in range(1, len(p)):
        y.append(y[p[v]] + s[0] - 2*s[v])
    return y

def cw(p, m):
    x = [1]*len(p)
    for _ in range(m):
        x = times_D(p,x)
    ratios = list(map(F,times_D(p,x),x))
    return min(ratios),max(ratios)

def outward(l,u):
    s = 10**12
    return (l*s).__floor__(),(u*s).__ceil__()

def describe(p):
    parents = set(p[1:])
    ids = {v:i for i,v in enumerate(sorted(parents))}
    edges = [(ids[p[v]],ids[v]) for v in sorted(parents) if v]
    t = [p.count(v)+(v!=0) for v in sorted(parents)]
    return edges,t

@cache
def comparator(n,D):
    p = [-1]
    i = 0
    while len(p)<n:
        p.extend([i]*min(n-len(p),D-(i!=0)))
        i += 1
    l,u = cw(p,52)
    x = [1]*n
    for _ in range(10):
        x = times_D(p,x)
    x = [max(1,v*10000//max(x)) for v in x]
    internal = set(p[1:])
    def mean(g,default):
        a = [x[v] for v in g]
        return sum(a)//len(a) if a else default
    L = mean((v for v in range(1,n) if p[v]!=0 and v not in internal),10000)
    B = mean((v for v in internal if v and p[v]!=0),3*L//4)
    B1 = mean((v for v in internal if v and p[v]==0),B)
    shift = max(0,min(B-B1,min(B,L)-1))
    return l,u,(x[0],B,L,shift)

margin = F(126,1000)
end = monotonic()+255

def search(n,D,k):
    cl,cu,(R,B,L,shift) = comparator(n,D)
    cut = F((cu*10**12).__ceil__(),10**12)+margin
    btot = (D-1)*k+2-n
    assert D-1 <= btot < 3*(D-1)
    lo = hi = margin
    winner = None
    tested = norm_reject = 0
    inf = 10**40
    leaf = (0,0,())
    for d0 in range(2,D+1):
        if monotonic()>end:
            raise TimeoutError
        root_deficit = D-d0
        if root_deficit>btot:
            continue
        # Bulk weights B (internal) and L (leaf); root weight R.
        # Subtract shift at each root neighbor. Their types may vary, so
        # replace ||x||^2 by an upper bound valid for every placement.
        mass = k*B+(n-k)*L+R-B-d0*shift
        norm_upper = k*B*B+(n-k)*L*L+R*R-B*B+d0*shift*(shift-2*min(B,L))
        budget = (norm_upper*cut/2).__floor__()
        def edge(h,b,top):
            w = (1+(D-1)*h-b)*L+(B-L)*h-top*shift
            return w*(mass-w)

        @cache
        def tree(h,b,top):
            if h==0:
                return edge(0,0,top) if b==0 else inf
            size = 1+(D-1)*h-b
            if not (0 <= b <= (D-2)*h and size <= n//2):
                return inf
            return edge(h,b,top)+min(forest(D-1-j,h-1,b-j,False)
                                     for j in range(min(b,D-2)+1))

        @cache
        def splits(c,h,b,top):
            out = []
            for a in range((h+c-1)//c,h+1):
                jmin = max(0,b-(D-2)*(h-a),1+(D-1)*a-n//2)
                for j in range(jmin,min((D-2)*a,b)+1):
                    left = tree(a,j,top)
                    if left<inf:
                        right = forest(c-1,h-a,b-j,top)
                        if right<inf:
                            out.append((left+right,a,j,right))
            return sorted(out)

        @cache
        def forest(c,h,b,top):
            if h==0:
                return c*edge(0,0,top) if b==0 else inf
            if c==0 or not 0<=b<=(D-2)*h:
                return inf
            z = splits(c,h,b,top)
            return z[0][0] if z else inf

        def enum_tree(h,b,top,limit):
            if tree(h,b,top)>limit:
                return
            e = edge(h,b,top)
            for j in range(min(b,D-2)+1):
                for price,kids in enum_forest(D-1-j,h-1,b-j,False,limit-e):
                    yield price+e,(h,b,kids)

        def enum_forest(c,h,b,top,limit):
            if forest(c,h,b,top)>limit:
                return
            if not h:
                yield c*edge(0,0,top),(leaf,)*c
                return
            for lb,a,j,right in splits(c,h,b,top):
                if lb>limit:
                    break
                for cost,head in enum_tree(a,j,top,limit-right):
                    for other,tail in enum_forest(c-1,h-a,b-j,top,limit-cost):
                        if not tail or head>=tail[0]:
                            yield cost+other,(head,)+tail

        for price,kids in enum_forest(d0,k-1,btot-root_deficit,True,budget):
            nodes = [(k,btot,kids)]
            p = [-1]
            mx = 0
            for i,(h,b,children) in enumerate(nodes):
                mx = max(mx,len(children)+(i!=0))
                nodes.extend(children)
                p.extend([i]*len(children))
            assert len(p)==n
            if mx!=D:
                continue
            if tested%2048==0:
                if monotonic()>end:
                    raise TimeoutError
                x = [R]+[(B if h else L)-shift*(p[i]==0)
                         for i,(h,b,kids2) in enumerate(nodes[1:],1)]
                assert sum(x)==mass and sum(v*v for v in x)<=norm_upper
                assert sum(v*w for v,w in zip(x,times_D(p,x)))==2*price
            tested += 1
            if sum(v*v for v in times_D(p,[1]*n))*cut.denominator**2 > n*cut.numerator**2:
                norm_reject += 1
                continue
            for m in (5,10,20,52,84):
                l,u = cw(p,m)
                if u<cl:
                    print("WIN n,D,k",n,D,k,"core edges and targets",describe(p),
                          "upper(T)",u,"lower(C)",cl,flush=True)
                    raise SystemExit
                if l>cut or (l>cu and m>=52):
                    break
            else:
                raise ArithmeticError(("unseparated",n,D,k,p,l,u))
            if l<=cut:
                lo = min(lo,l-cu)
                if u-cl<hi:
                    hi = u-cl
                    winner = (describe(p),outward(cl,cu),outward(l,u))
        for f in (forest,splits,tree):
            f.cache_clear()
    return tested,norm_reject,lo,hi,winner

# Natural finite extension: all orders strictly above the paper's theorem
# up to the full depth-three tree, with one or two extra internal vertices.
bestlo = besthi = margin
best = None
done = tested = rejects = 0
started = monotonic()
for k in range(7,40):
    block = [0,0,0]
    for D in (4,5,6):
        end_n = 1+D+D*(D-1)+D*(D-1)**2
        n0 = max(D*D+2,(k-3)*(D-1)+3)
        n1 = min(end_n,(k-1)*(D-1)+2)
        for n in range(n0,n1+1):
            try:
                cnt,nr,lo,hi,obj = search(n,D,k)
            except TimeoutError:
                print("TIME: first incomplete k,D,n",k,D,n,"fully completed cases",done,
                      "minimum clipped gap /10^12",outward(bestlo,besthi),
                      "witness",best,flush=True)
                raise SystemExit
            done += 1
            tested += cnt
            rejects += nr
            block = [block[0]+1,block[1]+cnt,block[2]+nr]
            bestlo = min(bestlo,lo)
            if hi<besthi:
                besthi,best = hi,(k,D,n,obj)
    print("completed k",k,"cases,Rayleigh survivors,norm rejects",block,
          "running min gap /10^12",outward(bestlo,besthi),
          "witness k,D,n",best[:3] if best else None,
          "seconds",round(monotonic()-started,1),flush=True)
expected = sum(2*D*(D-1)**2 for D in (4,5,6))
assert done==expected,(done,expected)
print("COMPLETE cases,Rayleigh survivors,norm rejects:",done,tested,rejects,
      "min gap /10^12",outward(bestlo,besthi),"witness",best)
```
