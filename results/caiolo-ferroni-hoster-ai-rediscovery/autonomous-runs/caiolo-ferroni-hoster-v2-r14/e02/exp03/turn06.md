```python
from functools import cache
from itertools import product
from math import comb

# A pencil transverse to BOTH supports: its spine is R=<e1,e3,e5>.
# In V/R the images of P and Q are the two axes. Keep all rational
# points over h directions, including or excluding either axis.
O, X, Y, K, N, W = range(6)  # zero, axes, kept/missing other line, full
dim = (0,1,1,1,1,2)
top = (3,2,2,1,W,1,1)

def pencil(q,h,px,py,sizes):
    @cache
    def gauss(a,b):
        if not 0 <= b <= a:
            return 0
        if b == 0 or b == a:
            return 1
        return gauss(a-1,b-1)+q**b*gauss(a-1,b)

    @cache
    def traces(a,ap,aq,c):
        # A=S intersect R, ap,aq are dimensions in the two coordinate
        # hyperplanes of R, and c is the dimension in their intersection.
        out = []
        for t in range(a+1):
            for tc in range(min(c,t)+1):
                def count(y):
                    if t-tc > y-c:
                        return 0
                    return gauss(c,tc)*gauss(y-c,t-tc)*q**((c-tc)*(t-tc))
                tot,p,b,both = map(count,(a,ap,aq,c))
                for tp,tq,v in ((t,t,both),(t,t-1,p-both),(t-1,t,b-both),
                                (t-1,t-1,tot-p-b+both)):
                    if v:
                        out.append((t,tp,tq,tc,v))
        return out

    @cache
    def below(S):
        # ex,ey indicate that S has a lift of the corresponding axis
        # INSIDE its supporting plane.
        a,ap,aq,c,L,ex,ey = S
        images = ([(O,1),(X,1),(Y,1),(K,h-px-py),
                   (N,q+1-h-(2-px-py)),(W,1)] if L==W
                  else [(O,1),(L,1)] if L else [(O,1)])
        out = []
        for t,tp,tq,tc,v in traces(a,ap,aq,c):
            for l,w in images:
                # A non-axis missing line cannot support any spanned flat.
                if not w or l==N:
                    continue
                total = q**(a-t)
                def lift_opts(on,has,pdim,tdim):
                    if not on:
                        return ((0,1),)
                    good = q**(pdim-tdim) if has else 0
                    return ((1,good),(0,total-good))
                xon,yon = l in (W,X),l in (W,Y)
                free = dim[l]-int(xon)-int(yon)
                for xx,kx in lift_opts(xon,ex,ap,tp):
                    for yy,ky in lift_opts(yon,ey,aq,tq):
                        mult = v*w*kx*ky*total**free
                        if mult:
                            out.append(((t,tp,tq,tc,l,xx,yy),mult))
        return out

    def single(m,n):
        @cache
        def lifts(S):
            a,ap,aq,c,L,ex,ey = S
            p,b = ap+ex,aq+ey
            # If L is a missing axis, old points span only S intersect R.
            # A saturated supporting plane and one generic point then
            # suffice to supply the missing rational dimension.
            if (L==X and not px and not (p==3 and m)) or (
                L==Y and not py and not (b==3 and n)):
                return ()
            I = (m,) if p==3 else range(min(m,2-p)+1)
            J = (n,) if b==3 else range(min(n,2-b)+1)
            return tuple((i,j,r) for i in I for j in J
                         if 0 < (r:=a+dim[L]+i*(p!=3)+j*(b!=3)) < 5)

        @cache
        def F(S,i,j,r):
            # Prop. 4.6, at 0, 1, -1; combine with 4.7 at the top.
            at_top = int(r==5)
            sg = (-1)**(r+1)
            f0,f1,fm = sg, sg*(r+1-at_top), sg*((r+1-at_top)%2)
            for T,w in below(S):
                for k,l,t in lifts(T):
                    if t>=r or k>i or l>j:
                        continue
                    d = r-t
                    mul = (-1)**(d+1)*w*comb(i,k)*comb(j,l)
                    g0,g1,gm = F(T,k,l,t)
                    f0 += mul*g0
                    f1 += mul*(d+1-at_top)*g1
                    if (d+1-at_top)%2:
                        fm += mul*gm
            return f0,f1,fm
        a,v,c = F(top,m,n,5)
        assert (v-16*a-c)%4 == 0
        return a,(v-16*a-c)//4,c
    return [[single(m,n) for n in sizes] for m in sizes]

def nd(v):
    out = []
    while v:
        out.append(v[0])
        v = [tuple(y-x for x,y in zip(a,b)) for a,b in zip(v,v[1:])]
    return out

def rect(g):
    return list(zip(*(nd(list(c)) for c in zip(*(nd(r) for r in g)))))

def evalg(c,i,j):
    return tuple(sum(comb(i,k)*comb(j,l)*v[s] for k,row in enumerate(c)
                     for l,v in enumerate(row)) for s in range(3))

# A rational flag's images in V/R visit at most ONE line. For fixed
# axis statuses and q, every flag number is therefore affine in h.
# For fixed h and bounded point counts it is polynomial of degree <=10
# in q by the graph counts and the O(q^10) rational-flag bound.
@cache
def pair(q,px,py):
    # Evaluate the affine counting formulas formally if h=3 exceeds
    # the number of available directions. No matroid is claimed there.
    return tuple(pencil(q,h,px,py,range(4)) for h in (2,3))

def packed(q,h,px,py):
    g0,g1 = pair(q,px,py)
    g = [[tuple(x+(h-2)*(y-x) for x,y in zip(a,b)) for a,b in zip(r,s)]
         for r,s in zip(g0,g1)]
    ans = []
    for bm,bn in product(range(2), repeat=2):
        Xs,Ys = range(1+2*bm),range(1+2*bn)
        c = rect([[g[bm+i][bn+j] for j in Ys] for i in Xs])
        def D(i,j):
            a,b,z = evalg(c,i,j)
            return (b*b-4*a*z,)
        dc = rect([[D(i,j) for j in range(2*len(Ys)-1)]
                   for i in range(2*len(Xs)-1)])
        ans.extend(v for row in dc for (v,) in row)
    return tuple(ans)

for px,py in ((0,0),(1,0),(1,1)):
    # u=h-2, v=q-1+px+py-h are nonnegative. They parameterize all
    # pencil sizes for the specified axis statuses; q>=2 for a field.
    # The formula is polynomial of total degree <=20 in (u,v), since
    # it is polynomial and O(q^20) on this whole cone.
    rows = []
    for u in range(23):
        rows.append(nd([packed(3-px-py+u+v,2+u,px,py)
                        for v in range(23-u)]))
    nonzero = []
    for v in range(23):
        for u,vec in enumerate(nd([row[v] for row in rows if len(row)>v])):
            for i,z in enumerate(vec):
                if z:
                    assert u+v <= 20
                    nonzero.append((z,u,v,i))
    print("kept axes",px,py,"nonzero",len(nonzero),
          "negatives",sum(x[0]<0 for x in nonzero),"minimum",min(nonzero),
          "four chamber constants",[rows[0][0][i] for i in (0,1,6,11)],
          flush=True)

    q,h = 5,3
    d = pencil(q,h,px,py,range(5))
    g0,g1 = pair(q,px,py)
    for m,n in product(range(5),repeat=2):
        bm,bn = int(m>0),int(n>0)
        c = rect([[tuple(2*y-x for x,y in zip(g0[bm+i][bn+j],g1[bm+i][bn+j]))
                   for j in range(1+2*bn)] for i in range(1+2*bm)])
        # 2*y-x is the extrapolation to h=4, so use h=3 directly here.
        c = rect([[g1[bm+i][bn+j] for j in range(1+2*bn)]
                  for i in range(1+2*bm)])
        assert evalg(c,m-bm,n-bn) == d[m][n]
    print("q=5,h=3 Gamma00 and Gamma44",d[0][0],d[4][4],flush=True)
```
