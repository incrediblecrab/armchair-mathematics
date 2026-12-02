```python
from math import comb, gcd
from functools import reduce, lru_cache
from collections import defaultdict, Counter
from time import monotonic

# Test actual conjecture rows of the eight reachable families targeted by
# the failing symmetric products, rather than only testing selected pencils.
def block(r):
    n = r//2
    L = [comb(r-1-i,i) for i in range((r-1)//2+1)][::-1]
    C = [r*comb(r-i,i)//(r-i) for i in range(n+1)][::-1]
    H = {}
    for i,li in enumerate(L):
        for j in range(n-i+1):
            h,rem = divmod(li*C[j]*C[n-i-j],r)
            assert not rem
            H[i,j] = h
    return H

def single(H,n,p):
    G = defaultdict(int)
    for (i,j),h in H.items():
        k = n-i-j
        if p:
            G[i,j+1] += (1+2*k)*h
            G[i,j] += (1+2*j)*h
            if i: G[i-1,j+1] += 2*i*h
        else:
            G[i,j] += (1+2*i)*h
            if j: G[i+1,j-1] += 2*j*h
            if k: G[i+1,j] += 2*k*h
    return G

def actual(r,k):
    H = block(r)
    for j in range(k):
        H = single(H,(r+j)//2,(r+j)%2)
    n,p = divmod(r+k,2)
    G = single(single(H,n,p),n+p,1-p)
    for (i,j),h in H.items():
        G[i+1,j] += 2*(p+n-i)*h
        G[i,j+1] += (1+2*(n-j))*h
        G[i,j] += (1+2*(i+j))*h
    assert all(v%2==0 for v in G.values())
    return n+1,{ij:v//2 for ij,v in G.items() if v}

# Independent check from the definitions: enumerate preorder outdegree
# sequences of plane trees, then assign multiset labels to their vertices.
def brute(parts):
    N = sum(parts)
    counts = Counter()
    def assign(deg):
        parent,lastsib,depth,stack = [-1],[-1],[0],[[0,deg[0],-1]]
        for j in range(1,N+1):
            while stack[-1][1]==0: stack.pop()
            v,nleft,last = stack[-1]
            parent.append(v)
            lastsib.append(last)
            depth.append(depth[v]+1)
            stack[-1][1:] = [nleft-1,j]
            stack.append([j,deg[j],-1])
        i,j = (sum((d%2==0) and (lev%2==p) for d,lev in zip(deg,depth))//2 for p in (0,1))
        rem = list(parts)
        labels = [0]*(N+1)
        def rec(v):
            if v>N:
                counts[i,j] += 1
                return
            lo = max(1,labels[parent[v]],labels[lastsib[v]] if lastsib[v]>=0 else 0)
            for a in range(lo,len(rem)+1):
                if rem[a-1]:
                    rem[a-1] -= 1
                    labels[v] = a
                    rec(v+1)
                    rem[a-1] += 1
        rec(1)
    def shapes(deg,open_slots,edges):
        if len(deg)==N+1:
            if open_slots==edges==0: assign(deg)
            return
        if open_slots:
            for a in range(edges+1):
                shapes(deg+[a],open_slots-1+a,edges-a)
    shapes([],1,N)
    return counts

for r,k in ((3,0),(4,0),(3,1),(4,1),(3,2)):
    d,G = actual(r,k)
    assert G == brute((r,)+(1,)*k+(2,))
print("Literal tree counts agree for five small instances of the same families.",flush=True)

# For reciprocal P of even degree 2m (after removing a forced 1+t),
# B(beta)=beta^m t^(-m)P(t), t+1/t=2-4/beta.
# Roots in 0<beta<1 each give TWO different negative reciprocal roots.
@lru_cache(None)
def kernels(m):
    if m==0: return (2,)
    if m==1: return (-4,2)
    a,b = kernels(m-1),kernels(m-2)
    out = [0]*(m+1)
    for i,h in enumerate(a):
        out[i] -= 4*h
        out[i+1] += 2*h
    for i,h in enumerate(b):
        out[i+2] -= h
    return tuple(out)

def transformed(P):
    assert P[0]>0 and P==P[::-1]
    d = len(P)-1
    if d%2:
        a = [P[0]]
        for h in P[1:-1]: a.append(h-a[-1])
        assert a[-1]==P[-1]
        P = a
    m = d//2
    c = [0]*m+[P[m]]
    for l in range(1,m+1):
        v = P[m-l]
        for j,h in enumerate(kernels(l)):
            c[m-l+j] += v*h
    g = reduce(gcd,c)
    return [v//g for v in c]

def mesh(c):
    m = len(c)-1
    if not m: return 0
    assert c[0] and c[-1]
    for extra in range(0,5):
        k = (m-1).bit_length()+extra
        M = 1<<k
        bits = 1+2*k
        den = 1<<bits
        terms = [v<<(bits*(m-i)) for i,v in enumerate(c)][::-1]
        left = [j*j for j in range(M+1)]
        grid = left+[den-j for j in reversed(left[:-1])]
        last = nr = 0
        for num in grid:
            a = terms[0]
            for b in terms[1:]: a = a*num+b
            sg = (a>0)-(a<0)
            if sg==0:
                assert 0<num<den
                nr += 1
            elif last*sg<0:
                nr += 1
            last = sg
        if nr==m: return m
    return None

start = monotonic()
for n,p,k in ((65,0,0),(65,0,6),(106,0,0),(106,0,12),
              (295,1,0),(295,1,6),(306,1,0),(306,1,12)):
    r = 2*n+p-k
    D,G = actual(r,k)
    done = total = fallbacks = 0
    for i in range(D+1):
        P = [G.get((i,j),0) for j in range(D-i+1)]
        if not any(P) or len(P)==1: continue
        assert P[0] and P[-1]
        B = transformed(P)
        nr = mesh(B)
        if nr is None:
            import sympy as sp
            x = sp.Symbol("x")
            f = sp.Poly.from_list(B[::-1],x,domain=sp.ZZ)
            nr = sum(mult*len(g.intervals(inf=0,sup=1,sqf=True)) for g,mult in f.sqf_list()[1])
            fallbacks += 1
            if nr != len(B)-1:
                F = sp.Poly.from_list(P[::-1],x,domain=sp.ZZ)
                Q = F.sqf_part()
                seq = Q.sturm()
                def V(e):
                    z = [sp.sign(g.LC())*e**g.degree() for g in seq]
                    return sum(x!=y for x,y in zip(z,z[1:]))
                print("actual row",(r,k,2),i,P,"squarefree degree and variations",
                      Q.degree(),V(-1),V(1),flush=True)
                assert V(-1)-V(1)==Q.degree()
        done += 1
        total += len(P)-1
        if monotonic()-start>235:
            print("time limit: (r,ones,2)",(r,k,2),"through i",i,
                  "nonconstant rows, certified roots, fallbacks",done,total,fallbacks,flush=True)
            raise SystemExit
    print("(r,ones,2)",(r,k,2),"nonconstant rows, certified roots, fallbacks",
          done,total,fallbacks,"seconds",int(monotonic()-start),flush=True)
```
