```python
from math import comb, cos, pi, isqrt
from collections import Counter
import numpy as np

R, Q, bits = 22, 8192, 32
D = 1 << bits
B = [[(-1)**i * comb(j-i,i) for i in range(j//2+1)] for j in range(R+1)]
tri = lambda r: r*(r-1)//2

def endpoints(q):
    G = [[int(j==0) for j in range(R+1)] for n in range(R+1)]
    for n in range(1,R+1):
        for j in range(1,n+1):
            G[n][j] = G[n-1][j-1] + q**j * G[n-1][j]
    full = [[1]]
    for r in range(1,R+1):
        # Gamma coordinates of (-1)^(r+1) [r]_x, followed by
        # sum_{j<r} (-1)^(j+1) N_j [j+1]_x H*_{PG(r-j-1,q)}.
        p = [[(-1)**(r+1)*v for v in B[r-1]] for _ in range(3)]
        for j in range(1,r):
            n,e,f = G[r][j],G[r-1][j],G[r-2][j]
            counts = (n,n-e,n-e-(q-2)*(e-f))
            v = [0]*len(p[0])
            for i,a in enumerate(full[r-j]):
                for k,b in enumerate(B[j]):
                    v[i+k] += a*b
            for row,N in zip(p,counts):
                s = (-1)**(j+1)*N
                for i,a in enumerate(v):
                    row[i] += s*a
        full.append(p[0])
        if r>=5:
            yield r, [[a*q**i for i,a in enumerate(row)] for row in p]

def signed(p,nodes):
    out = [p[0]]
    for k,t in enumerate(nodes,1):
        a = p[-1]
        for j,b in enumerate(p[-2::-1],1):
            a = -a*t + (b << (bits*j))
        out.append((-1)**k*a)
    return out+[p[-1]]

def exact(ps,ns):
    return min(ns,default=1)>0 and ns==sorted(set(ns)) and all(min(signed(p,ns))>0 for p in ps)

def find(ps):
    roots = []
    for p in ps:
        m = max(map(abs,p))
        z = np.roots([(-1)**i*(p[i]/m) for i in reversed(range(len(p)))])
        if any(abs(v.imag)>1e-5 or v.real<=0 for v in z):
            return False
        roots.append(sorted(v.real for v in z))
    ns = [round(D*(max(v[k] for v in roots)+min(v[k+1] for v in roots))/2)
          for k in range(len(roots[0])-1)]
    return exact(ps,ns)

nodes = {r:[round(D*(cos(k*pi/r)**-2+cos(k*pi/(r-2))**-2)/8)
            for k in range(1,(r-1)//2)] for r in range(5,R+1)}
rows = {}
for q in range(Q,Q+tri(R)+1):
    for r,ps in endpoints(q):
        if q-Q<=tri(r):
            for h,p in enumerate(ps):
                for i,v in enumerate(signed(p,nodes[r])):
                    rows.setdefault((r,h,i),[]).append(v)
bad, signs = [], Counter()
for key,L in rows.items():
    first = True
    while L:
        signs[(L[0]>0)-(L[0]<0)] += 1
        if L[0]<0 or (first and L[0]==0):
            bad.append((key,len(rows[key])-len(L)))
            break
        L = [y-x for x,y in zip(L,L[1:])]
        first = False
print("tail q >=",Q,"sign polynomials",len(rows),"Newton coefficient signs",dict(signs),
      "failed",len(bad),bad[:8],flush=True)

primes = [q for q in range(2,Q) if all(q%p for p in range(2,isqrt(q)+1))]
out, failures = Counter(), []
for q in primes:
    for r,ps in endpoints(q):
        if q==3 and r==7:
            assert [v//q**i for i,v in enumerate(ps[-1])] == [2931568640,13673100191,12312525360,1121729050]
        if exact(ps,nodes[r]):
            out["fixed separators"] += 1
        elif find(ps):
            out["adapted common separators"] += 1
        elif find(ps[:1]) and find(ps[1:]):
            out["undeleted separately"] += 1
        else:
            failures.append((q,r))
print("finite primes",len(primes),"exactly certified pairs",dict(out),
      "failed",len(failures),failures[:12])
print("sample r=9 tail node numerators over",D,":",nodes[9])
```
