```python
from math import comb, gcd
from functools import reduce

def projective_gammas(R, q):
    # Theorem 4.1, grouped by the penultimate flat; |mu_j|=q^binom(j,2).
    G, H, row = [(1,)], [[1]], [1]
    for r in range(1, R+1):
        row = [1]+[row[k-1]+q**k*row[k] for k in range(1,r)]+[1]
        h = [q**comb(r,2)]+[0]*(r-1)
        for k in range(r-1):
            w = row[k]*q**comb(r-k,2)
            for i, v in enumerate(H[k]):
                for j in range(1,r-k):
                    h[i+j] += w*v
        assert h == h[::-1]
        H.append(h)
        g = []
        for i in range((r-1)//2+1):
            g.append(h[i]-sum(v*comb(r-1-2*j,i-j) for j,v in enumerate(g)))
        G.append(tuple(g))
    return G

def prim(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    a = reduce(gcd,p,0)
    return [v//a for v in p]

def rem(p,g):
    # A positive scalar times the ordinary rational remainder.
    p = prim(p)
    while len(p)>=len(g):
        a,b = p[-1],g[-1]
        h = gcd(a,b)
        c,d = abs(b)//h, (a//h)*(1 if b>0 else -1)
        s = len(p)-len(g)
        p = prim([v*c-(g[i-s]*d if i>=s else 0) for i,v in enumerate(p)])
    return p

def chain(p,g):
    p,g = prim(p),prim(g)
    seq = [p]
    while g:
        seq.append(g)
        p,g = g,[-v for v in rem(p,g)]
    return seq

def variation(signs):
    signs = [v>0 for v in signs if v]
    return sum(a!=b for a,b in zip(signs,signs[1:]))

def sturm_negative(p):
    seq = chain(p,[i*p[i] for i in range(1,len(p))])
    return (variation([f[-1]*(-1)**(len(f)-1) for f in seq])
            -variation([f[0] for f in seq]))

def residue_signature(g,p):
    # Cauchy index of p/g: sum sign(p(xi)/g'(xi)) over real poles.
    seq = chain(g,rem(p,g))
    return (variation([f[-1]*(-1)**(len(f)-1) for f in seq])
            -variation([f[-1] for f in seq]))

def member(G,r,m,l,q):
    f = list(G[r])
    for i,c in enumerate(G[r-1]):
        f[i] -= m*c
    for i,c in enumerate(G[r-2]):
        f[i+1] -= l*c
    return prim([c*q**i for i,c in enumerate(f)])

fields = (2,3,4,5,7,8,9,11,13,16,23,31,64,127,256,1024)
R = 23
total = checks = 0
direct_fail = inter_fail = []
direct_fail, inter_fail = [], []
for q in fields:
    G = projective_gammas(R,q)
    signatures = set()
    for r in range(7,R+1):
        D = (q-1)**(r-2)
        degree = (r-1)//2
        g = prim([c*q**i for i,c in enumerate(G[r-1])])
        k = len(g)-1
        assert sturm_negative(g)==k
        # Both endpoints of the collapsed-line range; m does not change residues.
        sig = tuple(residue_signature(g,member(G,r,0,l,q)) for l in (0,D))
        signatures.add((r%2,tuple(s//k if s%k==0 else f"{s}/{k}" for s in sig)))
        certified = sig[0]==sig[1] and abs(sig[0])==k and (degree==k or sig[0]==-k)
        vertices = ((0,0),((q-1)*D,0),(q*D,D))
        if not all(min(member(G,r,m,l,q))>0 for m,l in vertices):
            certified = False
        if certified:
            total += 1
        else:
            inter_fail.append((q,r,sig))
        # Count roots directly at all vertices and at both ends of a
        # near-half-density slice. Clamp to feasible deletions first.
        m = min((q**r-1)//(2*(q-1)),q*D)
        samples = set(vertices) | {(m,max(0,m-(q-1)*D)),(m,m//q)}
        for m,l in sorted(samples):
            p = member(G,r,m,l,q)
            n = sturm_negative(p)
            checks += 1
            if n!=degree:
                direct_fail.append((q,r,m,l,n,degree,p))
    print("q",q,"orientations by rank parity:",sorted(signatures,key=str),flush=True)
print("Whole feasible triangles certified:",total,"of",len(fields)*(R-6))
print("Explicit negative-root Sturm counts:",checks,"failures:",direct_fail[:3])
print("Triangles not certified by common poles:",len(inter_fail),inter_fail[:30])
```
