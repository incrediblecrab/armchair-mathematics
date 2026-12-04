```python
from math import isqrt
from functools import lru_cache

# Compress the remaining finite search without enumerating clique/matching
# placements. x>=y are pre-hub-edge degrees, c>=2 is the clique size,
# i counts matching edges disjoint from the clique, and q=c+i.
# This screen also permits same-side matching edges.
D = 1 << 20
D2 = D*D
target = (16*D2)//25
def up(a,b):
    return -((-a)//b)
@lru_cache(None)
def root(x):
    return isqrt(x*D2)
@lru_cache(None)
def top(x):
    t = root(x)
    return t + (t*t != x*D2)

def run(q):
    # Old private incidence lost to degree increases, in units of one
    # incident pendant edge: <=c+(2i+c)*(1-1/sqrt(2)) <= 13q/10.
    K = 13*q                         # ten times the loss budget
    b = D*q*(q-1)//(2*(q+1))         # new leaf-edge weight, rounded down
    cq = q*(q-1)
    pen = (2*q+2)*D2
    loss_cs = isqrt(up(2*K*D2,10))+1  # sum sqrt(loss_side) <= sqrt(2K/10)
    stack = [(1,1176**2-1,0,1176**2-1)]
    boxes = points = xmax = ymax = calls = 0

    while stack:
        xl,xh,yl,yh = stack.pop()
        xl,yh = max(xl,yl),min(yh,xh)
        if xl>xh or yl>yh or xh+yh<q:
            continue
        calls += 1
        X,Y = root(xl),root(yl)
        U = top(xh+yh)
        cap = min(cq*D2, (xh+2)*D2+4*U*D)

        # Keep the large hub and a guaranteed contribution from the small
        # hub. R >= sqrt(x) + b + small - (.3s+K/10+.5)/sqrt(x).
        # For F=R^2-T the two spectral branches of turn 5 give
        # F >= R^2-x-3y+s-2q-2-min(cq,x+4sigma+2).
        small = max(0,(7*yl-K)*D2//(10*top(yh+1)))
        a = b+small
        positive = max(0,a-up((3*yh+K+5)*D2,10*X))
        flow = (2*X*a + positive**2 - (3*yh+2*q+3)*D2
                - up(K*D2,5) - cap)
        if flow>target:
            continue

        if Y:
            # Base F0 >= 0. Also, expanding R0^2, using s<=y and
            # sqrt((x-y)^2+4s^2)>=x-y, gives F0 >= (7sqrt(xy)-14y)/5.
            F0 = max(0,(7*X*Y-14*yh*D2)//5)
            loss = min(loss_cs, up(K*D2,10*Y),
                       top(yh)+up(K*D2,10*X))
            g = b-loss-up(D2,2*X)-up(D2,2*Y)
            # R0>=sqrt(x)+.4sqrt(y), and sqrt(x)<=sigma<=R0.
            if g>=0:
                v = 2*(X+2*Y//5)*g
                # The second branch contains 2sigma*g-sigma^2-4sigma-2,
                # a concave expression, so its minimum is at an endpoint.
                f = lambda t: 2*t*g-t*t-4*D*t-2*D2
                gain = g*g + max(v-cq*D2, min(f(X),f(U)),
                                 v-min(cq*D2,U*U+4*U*D+2*D2))
            else:
                gain = 2*(top(xh)+top(yh))*g-min(cq*D2,U*U+4*U*D+2*D2)
            if F0+gain-pen>target:
                continue

        if max(xh-xl,yh-yl)>7:
            if xh-xl>=yh-yl:
                t=(xl+xh)//2
                stack.extend(((xl,t,yl,yh),(t+1,xh,yl,yh)))
            else:
                t=(yl+yh)//2
                stack.extend(((xl,xh,yl,t),(xl,xh,t+1,yh)))
            continue

        # On small unresolved boxes split s as well. Give both hubs
        # denominator sqrt(d+1), safe whether or not the hub edge exists.
        maxs = min(yh,(xh+yh-q)//2)
        width = max(1,(maxs+8)//8)
        bad = False
        for sl in range(0,maxs+1,width):
            sh = min(maxs,sl+width-1)
            def hub(d,e):
                return max(7*sl,10*d-3*sh-K,0)*D2//(10*top(e+1))
            R = b+hub(xl,xh)+hub(yl,yh)
            old = sum(max(7*sl,10*d-3*sh,0)*D2//(10*top(e+1))
                      for d,e in ((xl,xh),(yl,yh)))
            R = max(R,b+old-up(K*D2,10*root(yl+1)))
            disc = root(max(0,xl-yh)**2+4*sl*sl)
            spread = R*R+(sl-2*(xh+yh)-cq)*D2+disc*D-pen
            sig2 = ((xl+yl)*D2+disc*D)//2
            clique = R*R+(sl-3*(xh+yh)-2*q-4)*D2+sig2-4*top(xh+sh)*D
            if max(spread,clique)<=target:
                bad=True
                break
        if bad:
            boxes += 1
            points += sum(max(0,min(yh,x)-yl+1) for x in range(xl,xh+1))
            xmax=max(xmax,xh); ymax=max(ymax,yh)
    return q,boxes,points,xmax,ymax,calls

rows=[run(q) for q in range(2,676)]
res=[r for r in rows if r[1]]
print("q still requiring a placement-sensitive check:",[r[0] for r in res])
print("upper count of residual (q,x,y) triples:",sum(r[2] for r in res))
print("total boxes visited:",sum(r[5] for r in rows))
print("residual (q, boxes, triples, xmax, ymax):",
      [r[:5] for r in res])
```
