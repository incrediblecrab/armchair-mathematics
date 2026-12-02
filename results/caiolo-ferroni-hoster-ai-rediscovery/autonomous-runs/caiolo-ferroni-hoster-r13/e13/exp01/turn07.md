```python
from functools import cache
from fractions import Fraction
from itertools import accumulate, combinations, combinations_with_replacement
from math import comb, gcd, lcm

# Quantify how far the quadratic discriminant stays from zero, rather
# than just checking its sign. First optimize over the flag-weight cone.
def flag_rows(ds):
    A, B = [(1,0,0)], [(0,0,0)]
    for d in ds:
        aa, bb = [(0,0,0)]*d, [(0,0,0)]*d
        sa = [0]*3
        sab = [0]*3
        total = tuple(map(sum,zip(*A)))
        for q,(x,y) in enumerate(zip(A,B)):
            h = comb(q+d-1,d-1)
            for i in range(3):
                sa[i] += x[i]
                sab[i] += x[i]+y[i]
            aa.append(tuple(h*v for v in sab))
            bb.append((0,h*(total[0]-sa[0]),h*(total[1]-sa[1])))
        A,B = aa,bb
    return list(zip(*(accumulate(x+y for x,y in zip(a,b))
                      for a,b in zip(zip(*A),zip(*B)))))

def hull(points):
    ps = sorted(set(points))
    def half(it):
        out = []
        for p in it:
            while len(out)>=2:
                a,b = out[-2:]
                if (b[0]-a[0])*(p[1]-a[1])>(b[1]-a[1])*(p[0]-a[0]):
                    break
                out.pop()
            out.append(p)
        return out[:-1]
    return half(ps)+half(reversed(ps))

def cone_margin(r):
    L = r-1
    profiles = []
    points = {}
    T = 16
    for pos in combinations_with_replacement(range(r),3):
        ds = [1]*L
        for i in pos:
            if i<L: ds[i] += 1
        C = flag_rows(ds)
        profiles.append(C)
        for t in (*range(2,T+1),None):
            if t is None:
                g = C[-1]
            else:
                g = tuple(sum(v*comb(t+q-1,q) for q,v in enumerate(col))
                          for col in zip(*C))
            p = (Fraction(g[0],g[1]),Fraction(g[2],g[1]))
            points.setdefault(p,(tuple(ds),t))
    # With gamma_1 normalized to one, maximize x*y on the convex hull.
    poly = hull(points)
    best = None
    for p,q in zip(poly,poly[1:]+poly[:1]):
        dx,dy = q[0]-p[0],q[1]-p[1]
        args = [Fraction(0),Fraction(1)]
        if dx*dy<0:
            s = -(dx*p[1]+dy*p[0])/(2*dx*dy)
            if 0<s<1: args.append(s)
        for s in args:
            x,y = p[0]+s*dx,p[1]+s*dy
            if best is None or x*y>best[0]:
                best = (x*y,x,y,p,q,s)
    prod,x,y,p,q,s = best
    # Tangent certificate A*gamma_0 + C*gamma_2 <= B*gamma_1.
    v = [y,2*x*y,x]
    den = lcm(*(w.denominator for w in v))
    a,b,c = [int(w*den) for w in v]
    d = gcd(a,b,c)
    a,b,c = a//d,b//d,c//d
    for rows in profiles:
        w = [b*y-a*x-c*z for x,y,z in rows]
        for t in range(2,T):
            assert sum(v*comb(t+i-1,i) for i,v in enumerate(w))>=0
        # For t=T+u, the coefficient of binom(u,j) is the
        # j-th forward difference at T (Vandermonde).
        for j in range(len(w)):
            assert sum(w[i]*comb(T+i-1,i-j) for i in range(j,len(w)))>=0
    assert Fraction(a*c,b*b)==1/(4*prod)
    print("ALL flag profiles, any final size: r",r,"(A,B,C)",(a,b,c),
          "certified gamma1^2/(4 gamma0 gamma2) >=",Fraction(a*c,b*b),
          "sharp on abstract hull at",points[p],points[q],"mix",s,flush=True)

for r in (5,6):
    cone_margin(r)

# Now optimize on actual matroids, exhaustively for the eight-point
# geometry, all four permitted sizes on EVERY point, all plane selections.
def br(x):
    return min(2,(x&7).bit_count())+min(2,(x&56).bit_count())+(x>>6).bit_count()

fs = [x for x in range(1,255) if all(br(x|1<<i)>br(x)
                                      for i in range(8) if not x>>i&1)]
old = [(br(x),x) for x in fs if br(x)<=3]
hs = [x for x in fs if br(x)>=4]
adj = [sum(1<<j for j,y in enumerate(hs) if j>i and br(x&y)<=2)
       for i,x in enumerate(hs)]
packs = [()]
parents = []
def visit(avail,par):
    while avail:
        z = avail & -avail
        avail ^= z
        i = z.bit_length()-1
        packs.append(packs[par]+(hs[i],))
        parents.append((par,i))
        visit(avail&adj[i],len(packs)-1)
visit((1<<len(hs))-1,0)
assert len(packs)==436

chains = {}
for h,x in sorted(old+[(3,p) for p in hs]):
    chains[h,x] = [((h,x),)]+[C+((h,x),) for i,y in old
                              if i<h and x&y==y for C in chains[i,y]]
covered = [[x for h,x in old if h==3 and x&p==x] for p in hs]

Z = 1<<80
mask = Z-1
D = [1,-1]
for _ in range(8): D.append(-D[-1]-Z*D[-2])

@cache
def boolean(d):
    return 1 if not d else -sum(comb(d,i)*boolean(i)*D[d-i] for i in range(d))

@cache
def row(n,cuts,d,j):
    if not cuts: return comb(n,d)*boolean(d+j) if d<=n else 0
    p,b = cuts[-1]
    if n>p:
        return sum(comb(n-p,u)*row(p,cuts,d-u,j+u) for u in range(min(n-p,d)+1))
    if d<b: return row(n,cuts[:-1],d,j)
    if d>b: return 0
    if b==0: return boolean(j)
    return (-sum(comb(j,h)*row(n,cuts[:-1],e,h)*D[b-e+j-h]
                 for e in range(b) for h in range(j+1))
            -sum(comb(j,h)*row(n,cuts,b,h)*D[j-h] for h in range(j)))

@cache
def nested(n,r,cuts):
    return sum(row(n,cuts,d,0)*D[r-d-1] for d in range(r))

@cache
def inc(n,r,cuts):
    return sum((-1)**(len(cuts)-k)*nested(n,r,sub)
               for k in range(len(cuts)+1) for sub in combinations(cuts,k))

def exact_kernel(sizes,r,chosen):
    n = sum(sizes)
    full = (1<<n)-1
    groups = [((1<<a)-1)<<(b-a) for a,b in zip(sizes,accumulate(sizes))]
    primal = [min(4,br(x),3 if any(x&p==x for p in chosen) else 4) for x in range(256)]
    rho = [min(r,x.bit_count()-4+primal[sum(1<<i for i,g in enumerate(groups)
                                             if x&g!=g)]) for x in range(full+1)]
    flats = {x for x,h in enumerate(rho) if all(rho[x|1<<i]>h
                                              for i in range(n) if not x>>i&1)}
    H = {full:(1,)}
    for x in sorted(flats-{full},reverse=True):
        out = [0]*(r-rho[x])
        outside = full^x
        mu = {0:1}
        u = 0
        while u!=outside:
            u = (u-outside)&outside
            y = x|u
            if y not in flats: continue
            d = rho[y]-rho[x]
            p = [0]*(d+1)
            v = u
            while v:
                v = (v-1)&u
                if v in mu: p[rho[x|v]-rho[x]] += mu[v]
            mu[u] = -sum(p)
            acc = 0
            for i in range(d):
                acc -= (-1)**d*p[i]
                for j,a in enumerate(H[y]): out[i+j] += acc*a
        H[x] = tuple(out)
    return H[min(flats)]

def packed_gamma(n,r,masses):
    w = {}
    cuts = {(h,x):(n-masses[x],n-masses[x]-4+h) for h,x in chains}
    for key,cs in chains.items():
        w[key] = sum(inc(n,r,tuple(cuts[k] for k in reversed(C)))
                     for C in cs if all(cuts[k][1]<r for k in C))
    g0 = nested(n,r,())+sum(w[key] for key in old)
    delta = [w[3,p]-sum(w[3,x] for x in cc) for p,cc in zip(hs,covered)]
    gs = [g0]
    for par,i in parents: gs.append(gs[par]+delta[i])
    return gs

vals=(1,2,4,8)
triples=list(combinations_with_replacement(vals,3))
profiles=sorted((a+b+c for j,a in enumerate(triples) for b in triples[j:]
                 for c in combinations_with_replacement(vals,2)),key=lambda s:(sum(s),s))
assert len(profiles)==2100
best={}
counts={r:[0,0,0] for r in (5,6)}
for sizes in profiles:
    n=sum(sizes)
    masses={x:sum(v for i,v in enumerate(sizes) if x>>i&1) for x in fs}
    for r in (5,6):
        if r>n-4: continue
        gs=packed_gamma(n,r,masses)
        counts[r][0]+=1
        counts[r][1]+=len(gs)
        seen=set()
        for idx,g in enumerate(gs):
            if g in seen: continue
            seen.add(g)
            a,b,c=g&mask,(g>>80)&mask,g>>160
            assert 0<min(a,b,c) and max(a,b,c)<n**r
            num,den=b*b,4*a*c
            if r not in best or num*best[r][1]<den*best[r][0]:
                best[r]=num,den,sizes,packs[idx],(a,b,c)
        counts[r][2]+=len(seen)
for r,(num,den,sizes,ps,g) in sorted(best.items()):
    print("EXHAUSTIVE",r,"profiles, pack-profile pairs, within-profile distinct tests",
          counts[r],"exact minimum",Fraction(num,den),"sizes",sizes,"planes",ps,"gamma",g,
          flush=True)
    if sum(sizes)<=14:
        H=exact_kernel(sizes,r,ps)
        expected=tuple(sum(a*comb(r-1-2*i,j-i) for i,a in enumerate(g)
                           if 0<=j-i<=r-1-2*i) for j in range(r))
        assert H==expected
        print("minimizing matroid direct interval-kernel H*",H,
              "gamma discriminant",num-den,flush=True)
```
