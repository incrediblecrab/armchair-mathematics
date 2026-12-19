```python
from math import comb, factorial
from collections import Counter

# Certify marked first-hit groups on infinite rays s=k+d, k>=d+2.
# After deleting the first row, let b_i^d=U^(d-i)|(1^i)>.
# Expanding Jacobi-Trudi along its first row and specializing at p_1=1
# gives v_d(k) = sum_i (-1)^i C(k+d,d-i) b_i^d.
# A cohort first hitting width k at k+a is U^(d-a)v_a(k-1):
# its coefficients in the SAME basis are those of v_a(k-1), padded by 0.
def vec(d,k):
    return [(-1)**i * comb(k+d,d-i) for i in range(d+1)]

def gram(d):
    # Normal order D^(d-i) U^(d-j) using DU-UD=I. Each surviving
    # matrix element between column shapes is 1.
    return [[sum(comb(d-i,l)*comb(d-j,l)*factorial(l)
                 for l in range(max(0,d-i-j), min(d-i,d-j)+1))
             for j in range(d+1)] for i in range(d+1)]

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def mv(G,v):
    return [dot(row,v) for row in G]

def sub(x,y):
    return [a-b for a,b in zip(x,y)]

D = 36
G = [gram(d) for d in range(D+3)]
stats = [Counter(),Counter()]
first = [None,None]
negative_values = [None,None]
earliest_ex = {}
total_rays = 0

for d in range(D+1):
    anchor = d+2
    degree = 4*d+3
    vals = [[[] for a in range(d+1)] for _ in range(2)]
    for k in range(anchor,anchor+degree+2):
        s = k+d
        v, vt = vec(d,k), vec(d,k+1)
        w, wt = vec(d+1,k-1), vec(d+1,k)
        yp, y = sub(vt,v), sub(wt,w)
        V, Z = mv(G[d],v), mv(G[d],yp)
        W, Yv = mv(G[d+1],w), mv(G[d+1],y)
        H,g,L,q,Y = dot(v,V),dot(v,Z),dot(w,W),dot(y,W),dot(y,Yv)
        B = H*((s+1)*L-Y)+g*(L+2*q)-(L+q)*q
        variance = H*dot(yp,Z)-g*g
        assert variance >= 0
        # Independently reconstruct the original margin using the h rows.
        h1 = dot(wt,mv(G[d+1],wt))
        v2,w1 = vec(d+2,k),vec(d+2,k-1)
        h2,l1 = dot(v2,mv(G[d+2],v2)),None
        # k-1 can be < d+2: Jacobi-Trudi straightens nonpartitions.
        # At k=d+2 the only oversized tail is (d+2), whose straightening
        # is zero, so its contribution to l1 is also zero.
        l1 = dot(w1,mv(G[d+2],w1))
        assert B+variance == H*(h2-l1)-h1*(h1-L)

        sums = [0,0]
        for a in range(d+1):
            e = vec(a,k-1)
            Hr,gr,qr,Yr = (dot(e,x) for x in (V,Z,W,Yv))
            # Marking either end of the crossing products: these are
            # (theta,phi)=(0,1) and (1,0) from the finite-vector test.
            z0 = Hr*((s+1)*L-Y)+gr*(L+2*q)-(L+q)*qr
            z1 = (s+1)*L*Hr-H*Yr+L*gr+(2*g-L-q)*qr
            for b,z in enumerate((z0,z1)):
                vals[b][a].append(z)
                sums[b] += z
                if z<0 and negative_values[b] is None:
                    negative_values[b]=(d,a,k,z)
        assert sums == [B,B]

    for a in range(d+1):
        total_rays += 1
        for b in range(2):
            col = vals[b][a]
            newton = []
            while len(col)>1:
                newton.append(col[0])
                col = sub(col[1:],col[:-1])
            assert col == [0]   # extra evaluation beyond the degree bound
            # deg(Hr)<=a+d, deg(gr)<=a+d-1, deg(qr)<=a+d+1,
            # deg(Yr)<=a+d. Thus each group has degree <= a+3d+3.
            assert not any(newton[a+3*d+4:])
            ok = min(newton)>=0
            stats[b]["certified" if ok else "mixed"] += 1
            if not ok and first[b] is None:
                j=next(j for j,x in enumerate(newton) if x<0)
                first[b]=(d,a,anchor,j,newton[j])
            if d<=2:
                while newton and newton[-1]==0:
                    newton.pop()
                earliest_ex[d,a,b]=newton

print("Rays: 0<=a<=d<=%d, k>=d+2, s=k+d, first hit k+a:" % D,total_rays)
for b,label in enumerate(("theta=0 phi=1","theta=1 phi=0")):
    print(label,dict(stats[b]),"first negative Newton coefficient",first[b],
          "first negative evaluated group",negative_values[b])
for (d,a,b),c in earliest_ex.items():
    print("d,a,allocation",d,a,b,"coefficients of binom(k-d-2,j):",c)
```
