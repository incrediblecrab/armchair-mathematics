```python
from sympy import ZZ, factor
from sympy.polys.rings import ring

R, q = ring("q", ZZ)
r = (0, 1, 1, 2, 2, 2, 3)
G = {(0, 0): R.one}
for h in range(1, 4):
    for k in range(h+1):
        G[h,k] = G.get((h-1,k), R.zero) + q**(h-k)*G.get((h-1,k-1), R.zero)

# Independent of the Chow recursion: enumerate flags of prescribed ranks
# and apply Boolean Mobius inversion and Theorem 4.9.
def flag_gamma(m, n):
    above = ((1,m,n,1,1,m*n,1), (0,1,0,1,0,n,1), (0,0,1,0,1,m,1),
             (0,0,0,1,0,0,1), (0,0,0,0,1,0,1), (0,0,0,0,0,1,1),
             (0,0,0,0,0,0,1))
    edges = {}
    for a in range(4):
        for s in range(7):
            edges[a,s] = [[] for _ in range(7)]
            for b in range(a,4):
                for t,c in enumerate(above[s]):
                    if c and (a,s) != (b,t):
                        z = c*G[3-a,b-a]*q**((3-b)*(r[t]-r[s]))
                        edges[a,s][b+r[t]].append(((b,t),z))
    flags = [{(0,0):R.one}]
    for mask in range(1,32):
        k = mask.bit_length()
        paths = {}
        for u,c in flags[mask ^ (1<<(k-1))].items():
            for v,w in edges[u][k]:
                paths[v] = paths.get(v,R.zero) + c*w
        flags.append(paths)
    beta = [sum(z.values(),R.zero) for z in flags]
    for j in range(5):
        for mask in range(32):
            if mask & (1<<j):
                beta[mask] -= beta[mask ^ (1<<j)]
    return [sum((beta[31^s] for s in range(16)
                 if not (s & (s<<1)) and s.bit_count()==k), R.zero)
            for k in range(3)]

a,b,c = flag_gamma(2,2), flag_gamma(2,3), flag_gamma(3,3)
# Each projected flag has weight 1, m+n, mn+2, or 2mn+m+n.
# Hence the following basis is exact, with u=m-2 and v=n-2.
rows = [(x,y-x,z-2*y+x) for x,y,z in zip(a,b,c)]
for i,row in enumerate(rows):
    print("gamma",i,"coefficients of (1,u+v,uv):",
          [str(factor(p.as_expr())) for p in row])

def val(p,t):
    return sum(int(c)*t**i for (i,),c in p.items())

for Q,M,N in ((2,2,2),(3,2,3),(5,5,5)):
    g = [val(x,Q)+(M+N-4)*val(y,Q)+(M-2)*(N-2)*val(z,Q) for x,y,z in rows]
    print("flag check",(Q,M,N),g,"D",g[1]**2-4*g[0]*g[2])

# Look for a compact sign certificate: if Gamma(-q/k)<0, its two
# zeros are distinct and negative. Check polynomial signs, not samples.
for k in range(2,13):
    p = [k*q*y-k*k*x-q*q*z for x,y,z in zip(*rows)]
    shifted = [sum((c*(q+2)**i for (i,),c in f.items()), R.zero) for f in p]
    if all(all(c >= 0 for c in f.values()) for f in shifted) and val(p[0],2)>0:
        print("separator -q/k, k =",k)
        print("coefficients of -k^2 Gamma(-q/k) in (1,u+v,uv):",
              [str(factor(f.as_expr())) for f in p])
        break
else:
    print("No simple separator certified; use the discriminant.")

# Check the full discriminant certificate independently, by length monomial.
terms = ((0,0),(1,0),(0,1),(1,1))
def bilinear(row):
    x,y,z = row
    return dict(zip(terms,(x,y,y,z)))
g0,g1,g2 = map(bilinear,rows)
D = {}
for (i,j) in terms:
    for (k,l) in terms:
        e = (i+k,j+l)
        D[e] = D.get(e,R.zero) + g1[i,j]*g1[k,l] - 4*g0[i,j]*g2[k,l]
assert all(min(i for i, in p)>=6 for p in D.values())
for (j,k),p in sorted(D.items()):
    if j>k:
        continue
    shifted = sum((c*(q+2)**(i-6) for (i,),c in p.items()), R.zero)
    print("u^%d v^%d"%(j,k),"degree",max(i for i, in shifted),
          "constant",val(shifted,0),"least nonzero coefficient",min(shifted.values()),
          "terms",len(shifted))
```
