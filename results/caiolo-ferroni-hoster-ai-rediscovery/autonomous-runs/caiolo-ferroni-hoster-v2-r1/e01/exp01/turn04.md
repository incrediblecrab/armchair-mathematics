```python
from math import comb, prod

def diffs(v):
    v = list(v)
    out = []
    while v:
        out.append(v[0])
        v = [tuple(y-x for x,y in zip(a,b)) for a,b in zip(v,v[1:])]
    return out

def kernel_grid(r,q):
    h,s = r-1,(r-1)//2
    L = [1]
    for k in range(1,r):
        L.append(L[-1]*(q**k-1))

    def pref(Y,j):
        return prod(Y//q**k-1 for k in range(j))

    def calc(X,P,full=False):
        # Z_ij counts rank-j superflats per rank-i flat. For i>0 they
        # are all ambient superspaces; Z_0j=P[j]/L[j] and Z_ir=1.
        # From the defining incidence inverse: C H* = B, where
        # C_ij=(-1)^(j-i) [j-i+1]_x Z_ij, B_ij=(-x)^(j-i) Z_ij.
        # H[i] holds L[h-i] times the last-column entry, through x^s.
        limit = h if full else s
        H = {}
        for i in reversed(range(r)):
            d = r-i
            row = [(-1)**(d+1)*L[h-i]*(k<d) for k in range(limit+1)]
            for j in range(i+1,r):
                k = j-i
                num = P[j] if i==0 else pref(q**(r-i)*X,k)
                factor,rem = divmod(L[h-i],L[k]*L[h-j])
                assert not rem
                factor *= (-1)**(k+1)*num
                for t in range(limit+1):
                    row[t] += factor*sum(H[j][max(0,t-k):t+1])
            H[i] = row
        g = []
        for k in range(s+1):
            g.append(H[0][k]-sum(comb(h-2*i,k-i)*g[i] for i in range(k)))
        if full:
            assert H[0] == [sum(comb(h-2*i,k-i)*g[i] for i in range(s+1)
                                  if 0<=k-i<=h-2*i) for k in range(h+1)]
            assert all(v%L[h]==0 for v in H[0]+g)
            print("binary affine reference, rank",r,"W =",[P[j]//L[j] for j in range(1,r)],
                  "H* ascending =",[v//L[h] for v in H[0]],"G =",[v//L[h] for v in g])
        def val(A,C):
            return sum(c*(-A)**i*C**(s-i) for i,c in enumerate(g))
        return ((g[0],g[-1],-val(2*q-2,5)) if r==6 else
                (g[0],g[-1],-val(q-1,3),val(q,1)))

    def flat(X,dY):
        return calc(X,[pref(q**r*X,j)-(pref(dY,j) if dY>=q**(j-1) else 0)
                       for j in range(1,r)] if False else
                    [0]+[pref(q**r*X,j)-pref(dY,j) for j in range(1,r)])
        # dY=q^d with d<j gives a zero factor. For formal large d,
        # dY=q^(r-1)*U, and all indicated divisions are exact.

    axis = range(1,h+2)
    result = {}
    for d in range(h):
        result["d="+str(d)] = diffs(flat(X,q**d) for X in axis)
    tab = [diffs(flat(U*V,q**(r-1)*U) for V in axis) for U in axis]
    result["d>=r-1"] = [c for col in zip(*tab) for c in diffs(col)]
    pencil = []
    for X in axis:
        P = [0]+[pref(q**r*X,j)-(q-1)*pref(q**(r-1)*X,j)
                 +(q-2)*pref(q**(r-2)*X,j) for j in range(1,r)]
        pencil.append(calc(X,P,full=q==2 and X==1))
    result["m=2"] = diffs(pencil)
    return result

for r in (6,7):
    h = r-1
    bound = r*h+1+h//2
    tables = [kernel_grid(r,q) for q in range(2,bound+3)]
    for key in tables[0]:
        rows = [tab[key] for tab in tables]
        profiles = [set() for _ in rows[0][0]]
        for col in zip(*rows):
            v = diffs(col)
            for k,profile in enumerate(profiles):
                assert min(c[k] for c in v)>=0
                assert v[0][k]>0
                support = [i for i,c in enumerate(v) if c[k]]
                profile.add((min(support),max(support),len(support)))
        print("r",r,key,"number of spatial Newton columns",len(rows[0]),
              "q-order support (first,last,count) for G0,Glead,signed separators:",profiles)
```
