```python
from math import comb, gcd
from time import monotonic
from functools import reduce

# At z=l/N, the sign tested is that of z^d gamma(-q(1-z)/z).
# The change of variable maps (0,1) bijectively to the negative real axis.
def grid_poly(g, q, N):
    d = len(g)-1
    h = gcd(*g)
    a = [0]*(d+1)
    for i,c in enumerate(g):
        v = (c//h)*(-q)**i
        for j in range(i+1):
            a[d-i+j] += (-1)**j*comb(i,j)*v
    return [v*N**(d-j) for j,v in reversed(list(enumerate(a)))]

def sign(a, l):
    v = 0
    for c in a:
        v = v*l+c
    return (v>0)-(v<0)

def mesh(gs,q):
    # Collect d+1 alternating common signs. Thus EVERY nonzero nonnegative
    # combination of the gs has d separate negative roots, with no rounding.
    d = len(gs[0])-1
    for N in (256,1024,4096,16384):
        polys = [grid_poly(g,q,N) for g in gs]
        runs = []
        prev = 0
        for l in range(N+1):
            s = sign(polys[0],l)
            if s and all(sign(p,l)==s for p in polys[1:]):
                if s!=prev:
                    runs.append([])
                    prev=s
                runs[-1].append(l)
        if len(runs)==d+1:
            return N,[0]+[v[len(v)//2] for v in runs[1:-1]]+[N]
    return None

def passes(g,q,cert):
    N,ls = cert
    p = grid_poly(g,q,N)
    d = len(g)-1
    return all(sign(p,l)==(-1)**(d-i) for i,l in enumerate(ls))

def family_stream(q,R):
    G, P = [[1]], [[1]]
    S = [[(-1)**i*comb(j-i,i) for i in range(j//2+1)] for j in range(R+1)]
    for n in range(1,R+1):
        a = G[-1]+[0]
        G.append([q**j*a[j]+(a[j-1] if j else 0) for j in range(n+1)])
        d = (n-1)//2
        T = []
        for j in range(1,n):
            v = [0]*(d+1)
            for i,c in enumerate(S[j]):
                w = (-1)**(j+1)*c
                for h,y in enumerate(P[n-j]):
                    v[i+h] += w*y
            T.append(v)
        T.append([(-1)**(n+1)*c for c in S[n-1]])
        full = [sum(G[n][j]*T[j-1][i] for j in range(1,n+1))
                for i in range(d+1)]
        P.append(full)
        if n<12:
            continue
        L = [[sum(G[s][j]*T[j-1][i] for j in range(1,s+1))
              for i in range(d+1)] for s in range(1,n)]
        gs = [[a-v for a,v in zip(full,loss)] for loss in L]
        B = [a-(q-1)*v+(q-2)*w for a,v,w in zip(full,L[-1],L[-2])]
        yield n,gs,B

start = monotonic()
for q,R in ((2,60),(3,60),(5,60),(7,48),(17,48),(101,48),(1009,40)):
    failed = []
    singles = pencils = common = extra = 0
    last = 0
    for r,gs,B in family_stream(q,R):
        last = r
        cert = mesh([gs[-1]] if q==2 else [gs[-1],B],q)
        if cert:
            pencils += 1
        else:
            failed.append((r,"pencil common mesh"))
        for s,g in enumerate(gs,1):
            if cert and passes(g,q,cert):
                common += 1
            elif mesh([g],q):
                extra += 1
            else:
                failed.append((r,"single",s))
            singles += 1
        if r in (12,40,60) and q in (2,101):
            print("example (r,q), exact pencil mesh (denominator,numerators)",
                  (r,q),cert,flush=True)
        if monotonic()-start>235:
            break
    print("q",q,"r=12..",last,"single cases",singles,"using pencil mesh",common,
          "using own mesh",extra,"whole pencil segments certified",pencils,
          "uncertified",failed,"seconds",int(monotonic()-start),flush=True)
    if monotonic()-start>235:
        break
```
