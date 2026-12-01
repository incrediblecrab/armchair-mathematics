```python
from itertools import product
from math import comb, prod

def dual(n, cap, tail, R):
    # tail singleton blocks are recorded by their total occupancy.
    def rank(u, h):
        return min(R, sum(u)+h, 1+h+sum(map(min, u, cap)))
    assert rank(n, tail) == R
    flats = []
    for u in product(*(sorted(set(range(k+1)) | {v}) for v,k in zip(n,cap))):
        for h in range(min(tail,R-1)+1):
            r = rank(u,h)
            if r >= R:
                continue
            if h < tail and rank(u,h+1) == r:
                continue
            if all(rank(u[:i]+(a+1,)+u[i+1:],h)>r for i,a in enumerate(u) if a<n[i]):
                flats.append((r,u+(h,)))
    flats.sort()
    flats.append((R,n+(tail,)))
    # Independent route: Propositions 4.6 and 4.7, counting lower flats
    # inside a fixed upper flat instead of extensions of a flag.
    known = [(0,flats[0][1],[1])]
    for r,v in flats[1:]:
        layers = [[0]*(j+1) for j in range(r)]
        for t,u,P in known:
            if t >= r or any(a>b for a,b in zip(u,v)):
                continue
            w = prod(comb(b,a) for a,b in zip(u,v))
            for j,c in enumerate(P):
                layers[t][j] += w*c
        F = [0]*(r+1)
        for t,row in enumerate(layers):
            d = r-t
            for j,c in enumerate(row):
                z = (-1)**(d+1)*c
                for l in range(d+1):
                    F[l+j] += z
        known.append((r,v,F))
    H = F.copy()
    for t,row in enumerate(layers):
        d = R-t
        for j,c in enumerate(row):
            H[d+j] += (-1)**d*c
    assert H.pop() == 0 and H == H[::-1]
    G = []
    for j in range((R-1)//2+1):
        G.append(H[j]-sum(c*comb(R-1-2*i,j-i) for i,c in enumerate(G)))
    return tuple(G),tuple(H)

assert dual((4,),(2,),0,3) == ((3,5),(3,11,3))

def differences(origin,degs,fun):
    I = list(product(*(range(d+1) for d in degs)))
    V = {i:fun(*(x+y for x,y in zip(origin,i))) for i in I}
    D = {}
    for i in I:
        coeff = [0]*len(V[i])
        for h in product(*(range(d+1) for d in i)):
            w = (-1)**(sum(i)-sum(h))*prod(comb(b,a) for a,b in zip(h,i))
            for j,c in enumerate(V[h]):
                coeff[j] += w*c
        D[i] = tuple(coeff)
    assert all(c>0 for c in D[tuple(0 for _ in degs)])
    return list(D.values())

def summarize(name,V,tests):
    nz = [g for g in V if any(g)]
    def test(g,p,q,sgn):
        return sgn*sum(c*p**j*q**(len(g)-1-j) for j,c in enumerate(g))
    print(name, "grid entries/nonzero", (len(V),len(nz)),
          "signed minima", [min(test(g,*t) for g in nz) for t in tests],
          "coefficient minima", tuple(map(min,zip(*nz))))

six = [(-1,1,1),(-1,3,-1),(0,1,1)]
seven = [(-4,1,-1),(-1,1,1),(-1,7,-1),(0,1,1)]
for cap,ex in [((1,1,3),(37,4,8)),((1,2,3),(37,7,4))]:
    R = sum(cap)+1
    V = []
    for A in product(range(2),repeat=3):
        if any(A):
            V += differences(tuple(k+a for k,a in zip(cap,A)),
                             tuple(k*a for k,a in zip(cap,A)),
                             lambda *n:dual(n,cap,0,R)[0])
    summarize(str(cap),V,six if R==6 else seven)
    print("sample",ex,dual(ex,cap,0,R))

V = []
for origin,degs in [((2,2,0),(1,4,5)),((1,2,0),(0,4,5)),((2,1,0),(1,0,5))]:
    V += differences(origin,degs,lambda s,k,q:dual((s,k,k,k,k),(1,)*5,q,6)[0])
summarize("truncated pencil",V,six)
print("pencil sample (s,k,q)=(37,4,9)",dual((37,4,4,4,4),(1,)*5,9,6))
```
