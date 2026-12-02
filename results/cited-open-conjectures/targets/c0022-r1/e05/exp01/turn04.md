```python
from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from math import isqrt
import sympy as sp

# Use every distance-relation union of these verified Golay translation
# graphs as a possible half, including a component if the union disconnects.
def cayley(S):
    S = sorted(set(S) - {0})
    dist = {0: 0}
    q = deque([0])
    while q:
        x = q.popleft()
        for z in S:
            y = x ^ z
            if y not in dist:
                dist[y] = dist[x] + 1
                q.append(y)
    layers = {}
    for x, i in dist.items():
        a = b = 0
        for z in S:
            j = dist[x ^ z]
            a += j == i-1
            b += j == i+1
        if layers.setdefault(i, (a,b)) != (a,b):
            return None
    d = max(layers)
    return tuple(layers[i][1] for i in range(d)), tuple(layers[i][0] for i in range(1,d+1))

powers = [1]
for _ in range(22):
    v = powers[-1] << 1
    powers.append(v ^ (0xae3 if v & 2048 else 0))
cols = [2048] + [2048 ^ v for v in powers]

source = defaultdict(list)
for p in range(6):
    H = {0}
    for v in cols[:p]:
        H |= {x ^ v for x in H}
    for s in range(6-p):
        S = [min(x ^ v for v in H) for x in cols[p+s:]]
        for bit in (0,4096):
            arr = cayley([x ^ bit for x in S])
            if arr is not None:
                source[arr].append((p,s,bool(bit)))

def relations(B,C):
    d = len(B)
    n = d+1
    b,c = B+(0,), (0,)+C
    a = [B[0]-x-y for x,y in zip(b,c)]
    T = [[c[i] if j==i-1 else b[i] if j==i+1 else a[i] if j==i else 0
          for j in range(n)] for i in range(n)]
    V = [[[int(i==j) for j in range(n)] for i in range(n)], T]
    for h in range(1,d):
        N = []
        for i in range(n):
            row = []
            for j in range(n):
                y = sum(T[i][l]*V[-1][l][j] for l in range(max(0,i-1),min(n,i+2)))
                y -= a[h]*V[-1][i][j] + b[h-1]*V[-2][i][j]
                z,r = divmod(y,c[h+1])
                assert not r and z>=0
                row.append(z)
            N.append(row)
        V.append(N)
    for mask in range(1,1<<d):
        J = [j for j in range(1,n) if mask & (1<<(j-1))]
        N = [[sum(V[j][i][l] for j in J) for l in range(n)] for i in range(n)]
        dist = {0:0}
        q = deque([0])
        while q:
            i = q.popleft()
            for l,z in enumerate(N[i]):
                if z and l not in dist:
                    dist[l] = dist[i]+1
                    q.append(l)
        f = max(dist.values())
        if f<2:
            continue
        layers = {}
        for i,h in dist.items():
            pair = tuple(sum(N[i][l] for l,t in dist.items() if t==h+e) for e in (-1,1))
            if layers.setdefault(h,pair)!=pair:
                break
        else:
            yield (tuple(layers[h][1] for h in range(f)),
                   tuple(layers[h][0] for h in range(1,f+1))),tuple(J)

halves = {}
for (B,C),labels in source.items():
    for key,J in relations(B,C):
        halves.setdefault(key,(labels[0],J))

def reconstruct(B,C):
    K = B[0]
    for k in range(2,K-B[1]+2):
        t,r = divmod(k*(k-1),K)
        if r or not 1<=t<=k:
            continue
        c = [0,1]
        for j in range(1,len(C)+1):
            z,r = divmod(t*C[j-1],c[-1])
            if r or not 1<=z<=k:
                break
            c.append(z)
            if j==len(C):
                if z<k:
                    c.append(k)
                b = tuple(k-v for v in c[:-1])
                assert all(t*B[h]==b[2*h]*b[2*h+1] for h in range(len(B)))
                if len(b)>=5:
                    yield (b,tuple(c[1:])),t
                break
            if z==k:
                break
            y,r = divmod(t*B[j],k-z)
            if r or not 1<=y<k:
                break
            c.append(k-y)

def half_spec(B,C):
    X = sp.Poly(sp.Symbol('x'), sp.Symbol('x'))
    b,c = B+(0,), (0,)+C
    a = [B[0]-x-y for x,y in zip(b,c)]
    P,T = X**0,X-a[0]
    for i in range(1,len(b)):
        P,T = T,(X-a[i])*T-c[i]*b[i-1]*P
    roots = sorted(T.ground_roots(),reverse=True)
    # Every relation component is a Cayley graph on an elementary abelian 2-group.
    assert len(roots)==len(b) and all(z.is_Integer for z in roots)
    eta = int(roots[1])
    w = [F(1),F(eta,B[0])]
    for i in range(1,len(B)):
        w.append(((eta-a[i])*w[i]-c[i]*w[i-1])/b[i])
    assert (eta-a[-1])*w[-1] == c[-1]*w[-2]
    return eta,w

def sign(a,h,M):
    if not a:
        return (h>0)-(h<0)
    if not h or (a>0)==(h>0):
        return (a>0)-(a<0)
    v = a*a-M*h*h
    return ((v>0)-(v<0))*(1 if a>0 else -1)

parents = {}
for (B,C),label in halves.items():
    for key,t in reconstruct(B,C):
        parents[key] = (B,C,label,t)

print("distinct verified starting graphs",len(source),
      "relation unions tested",sum((1<<len(B))-1 for B,C in source),
      "distinct half inputs of diameter >=2",len(halves),
      "distinct reconstructed arrays of diameter >=5",len(parents))
counts = Counter()
for (b,c),(B,C,label,t) in parents.items():
    eta,w = half_spec(B,C)
    k,d = b[0],len(b)
    M = k+t*eta
    assert M>0
    bb,cc = b+(0,), (0,)+c
    u = []
    for i in range(d+1):
        j = i//2
        if i%2==0:
            u.append((w[j],F(0)))
        else:
            y = cc[i]*w[j] + (bb[i]*w[j+1] if bb[i] else 0)
            u.append((F(0),y/M))
    for i,(a,h) in enumerate(u):
        A,H = u[i-1] if i else (0,0)
        E,G = u[i+1] if i<d else (0,0)
        assert not sign(M*h-cc[i]*A-bb[i]*E, a-cc[i]*H-bb[i]*G,M)
    def D(i,j):
        a,h = u[i]
        A,H = u[j]
        return i*i*(1-A)-j*j*(1-a),j*j*h-i*i*H
    ep = sign(*D(d-1,d),M)
    counts["endpoint",ep] += 1
    hits = []
    for i in range(d//2+1,d-1):
        s,z = sign(*D(i,d-1),M),sign(*D(i,d),M)
        counts["interior",i%2,s,z] += 1
        if s==z==1:
            hits.append(i)
    if ep>=0 or hits:
        print("exception: half source (punctures,shortenings,extra parity), relation(s):",label,
              "half array:",(B,C),"parent array:",(b,c),"direct Cayley realization(s):",
              source.get((b,c),[]),"half eta:",eta,"parent theta^2:",M,"hits:",hits)
        z = isqrt(M)
        if z*z==M:
            uq = [a+h*z for a,h in u]
            print("  scores:",[(i,str(F(i*i)*(1-uq[1])/(1-uq[i]))) for i in range(d//2+1,d+1)])
            print("  exact interior D(i,d-1),D(i,d):",
                  [(i,*[str(i*i*(1-uq[j])-j*j*(1-uq[i])) for j in (d-1,d)])
                   for i in range(d//2+1,d-1)])
print("exact sign counts",sorted(counts.items()))
```
