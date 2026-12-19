```python
from fractions import Fraction as F
from functools import cache
from time import monotonic

def mul(p,x):
    s = x[:]
    for i in range(len(p)-1,0,-1):
        s[p[i]] += s[i]
    y = [sum(s[1:])]
    for i in range(1,len(p)):
        y.append(y[p[i]]+s[0]-2*s[i])
    return y

def cw(p,m):
    x = [1]*len(p)
    for _ in range(m):
        x = mul(p,x)
    rr = list(map(F,mul(p,x),x))
    return min(rr),max(rr)

def complete(n,D):
    q,r = divmod(n-2,D-1)
    t = [D]*q+([r+1] if r else [])
    p = [-1]
    for i,d in enumerate(t):
        p.extend([i]*(d-(i!=0)))
    assert len(p)==n
    return p

def outward(l,u):
    s = 10**12
    return ((s*l).__floor__(),(s*u).__ceil__())

def run(n,D,k,primary=False):
    cl,cu = cw(complete(n,D),48)
    U = F((cu*10**12).__ceil__(),10**12)
    margin = F(126,1000)
    cut = U+margin
    btot = (D-1)*k+2-n
    assert D-1 <= btot < 3*(D-1)

    # Root at a centroid. Encode each rooted subtree by its internal count
    # h and its total degree deficit b. Its size is 1+(D-1)h-b.
    # The fixed Rayleigh vector is 3 on internal vertices and 4 on leaves.
    # For each edge its contribution to x'Dx/2 is mass*(total-mass).
    total = 4*n-k
    norm2 = 16*n-7*k
    budget = (norm2*cut/2).__floor__()
    ss_cap = (n*cut**2).__floor__()
    leaf_cost = 4*(total-4)
    inf = 10**30
    leaf = (0,0,())

    def edge(h,b):
        mass = 4*(1+(D-1)*h-b)-h
        return mass*(total-mass)

    @cache
    def treecost(h,b):
        if h == 0:
            return leaf_cost if b == 0 else inf
        if not (0 <= b <= (D-2)*h and 1+(D-1)*h-b <= n//2):
            return inf
        return edge(h,b)+min(forestcost(D-1-d,h-1,b-d)
                             for d in range(min(D-2,b)+1))

    @cache
    def splits(c,h,b):
        out = []
        # At least one child has h_i >= ceil(h/c); take a largest first.
        for a in range((h+c-1)//c,h+1):
            jlo = max(0,b-(D-2)*(h-a),1+(D-1)*a-n//2)
            for j in range(jlo,min(b,(D-2)*a)+1):
                left = treecost(a,j)
                if left >= inf:
                    continue
                right = forestcost(c-1,h-a,b-j)
                if right < inf:
                    out.append((left+right,a,j,right))
        return sorted(out)

    @cache
    def forestcost(c,h,b):
        if h == 0:
            return c*leaf_cost if b == 0 else inf
        if c == 0 or not 0 <= b <= (D-2)*h:
            return inf
        z = splits(c,h,b)
        return z[0][0] if z else inf

    def trees(h,b,limit):
        if treecost(h,b)>limit:
            return
        e = edge(h,b)
        for d in range(min(D-2,b)+1):
            for price,kids in forests(D-1-d,h-1,b-d,limit-e):
                yield price+e,(h,b,kids)

    def forests(c,h,b,limit):
        if forestcost(c,h,b)>limit:
            return
        if h == 0:
            yield c*leaf_cost,(leaf,)*c
            return
        for lb,a,j,right in splits(c,h,b):
            if lb>limit:
                break
            for price,head in trees(a,j,limit-right):
                for rest,tail in forests(c-1,h-a,b-j,limit-price):
                    if not tail or head >= tail[0]:
                        yield price+rest,(head,)+tail

    weighted = norm = spectral = near = 0
    gaplo = gaphi = margin
    witness = None
    for d in range(min(btot,D-2)+1):
        for price,kids in forests(D-d,k-1,btot-d,budget):
            # Two possible centroid roots may represent the same unrooted tree.
            nodes = [(k,btot,kids)]
            p = [-1]
            degrees = []
            for i,(h,b,children) in enumerate(nodes):
                if h:
                    degrees.append(len(children)+(i!=0))
                nodes.extend(children)
                p.extend([i]*len(children))
            assert len(p)==n and len(degrees)==k
            if max(degrees)!=D or (primary and sorted(degrees)!=[2,2]+[6]*8):
                continue
            if weighted==0:
                x = [3 if h else 4 for h,b,children in nodes]
                assert sum(a*b for a,b in zip(x,mul(p,x))) == 2*price
            weighted += 1
            tx = mul(p,[1]*n)
            if sum(v*v for v in tx)>ss_cap:
                norm += 1
                continue
            spectral += 1
            for m in (4,8,16,32,48,80):
                l,u = cw(p,m)
                if u<cl:
                    print("WIN",n,D,"parent array",p,"upper(T)",u,"lower(C)",cl,flush=True)
                    raise SystemExit
                if l>cut or (l>U and m>=48):
                    break
            else:
                raise ArithmeticError(("unseparated",n,D,p,l,u,cl,U))
            if l<=cut:
                near += 1
                gaplo = min(gaplo,l-cu)
                if u-cl < gaphi:
                    gaphi = u-cl
                    witness = p
    for f in (forestcost,splits,treecost):
        f.cache_clear()
    return (weighted,norm,spectral,near),gaplo,gaphi,witness

start = monotonic()
st,lo,hi,p = run(44,6,10,True)
print("independent centroid enumeration, primary:",st,
      "gap endpoints / 10^12:",outward(lo,hi),flush=True)
assert outward(lo,hi)==(125437989660,125437989661)

for k in range(11,17):
    for D in (4,5,6):
        tall = [0]*4
        low = high = F(126,1000)
        wit = None
        orders = range((k-3)*(D-1)+3,(k-1)*(D-1)+3)
        for n in orders:
            if monotonic()-start>235:
                print("TIME CHECK: next unprocessed (k,D,n)",(k,D,n),flush=True)
                raise SystemExit
            st,l,u,p = run(n,D,k)
            tall = [a+b for a,b in zip(tall,st)]
            low = min(low,l)
            if u<high:
                high,wit = u,(n,p)
            print("done",k,D,n,"retained by weighted bound, norm rejects, CW, near",
                  st,"seconds",round(monotonic()-start,1),flush=True)
        print("BLOCK",k,D,(orders.start,orders.stop-1),tall,
              "min(gap,0.126) endpoints / 10^12:",outward(low,high),
              "witness:",wit,flush=True)
```
