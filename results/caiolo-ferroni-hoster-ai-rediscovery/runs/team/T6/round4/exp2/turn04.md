```python
from math import comb, gcd, lcm
from fractions import Fraction as Q
from itertools import combinations, groupby

def model(n,m):
    r = n-3
    def rk(i,j):
        return i+j-3+min(3,min(2,m-i)+n-m-j)
    flats = sorted((rk(i,j),i,j) for i in range(m+1) for j in range(n-m+1)
                   if (i==m or rk(i+1,j)>rk(i,j))
                   and (j==n-m or rk(i,j+1)>rk(i,j)))
    rows = []
    for d,i,j in flats:
        F = [int(d==0)]+[0]*d
        H = [0]*(d+1)
        for e,u,v,A in rows:
            if u>i or v>j:
                continue
            h = d-e
            w = (-1)**h*comb(i,u)*comb(j,v)
            for s,a in enumerate(A):
                H[s+h] += w*a
                for k in range(h+1):
                    F[s+k] -= w*a
        rows.append((d,i,j,F))
        if d==r:
            H = [a+b for a,b in zip(H,F)]
            assert H.pop()==0 and H==H[::-1]
            G = []
            for s in range((r-1)//2+1):
                a = H[s]
                G.append(a)
                for k in range(r-2*s):
                    H[s+k] -= a*comb(r-1-2*s,k)
            assert not any(H)
            return tuple(G)

def vertices(n,base,delta):
    # For each largest actual line M fix one copy; allow all remaining
    # multiplicities to be REAL and nonnegative. Two budget inequalities
    # give vertices with support of size at most two.
    vs = {tuple(map(Q,base))}
    B = comb(n,2)
    for M in range(3,n):
        U, V = B-comb(M,2),comb(n-M,2)
        ks = range(3,min(M,n-M+1)+1)
        def add(terms):
            vs.add(tuple(Q(b+delta[M][j])+sum(z*delta[k][j] for k,z in terms)
                         for j,b in enumerate(base)))
        add([])
        for k in ks:
            z = min(Q(U,comb(k,2)),Q(V,comb(k-1,2)))
            add([(k,z)])
        for k,h in combinations(ks,2):
            a,b,c,d = comb(k,2),comb(h,2),comb(k-1,2),comb(h-1,2)
            det = a*d-b*c
            z,w = Q(U*d-b*V,det),Q(a*V-U*c,det)
            if z>=0 and w>=0:
                add([(k,z),(h,w)])
    out = []
    for v in vs:
        den = lcm(*(c.denominator for c in v))
        out.append((tuple(int(c*den) for c in v),den))
    return out

def knapsack(B,value,items):
    dp = [0]*(B+1)
    for w,c in items:
        if c<0:
            for j in range(w,B+1):
                dp[j] = min(dp[j],dp[j-w]+c)
    return value+dp[B]

for n in range(10,15):
    base = model(n,0)
    delta = {m:tuple(a-b for a,b in zip(model(n,m),base)) for m in range(3,n)}
    verts = vertices(n,base,delta)
    g,B = len(base)-1,comb(n,2)
    def functional(z):
        if z is None:
            return lambda G:G[-1]
        p,q = -z.numerator,z.denominator
        weights = [p**j*q**(g-j) for j in range(g+1)]
        return lambda G:sum(a*b for a,b in zip(G,weights))
    def margins(z,sign):
        f = functional(z)
        a = knapsack(B,sign*f(base),[(comb(k,2),sign*f(v)) for k,v in delta.items()])
        b = min(Q(sign*f(v),d) for v,d in verts)
        return a,b

    # Include 0 explicitly: at n=14 even 1/1024 may skip the first root.
    zs = sorted({Q(0)}|{Q(1,j) for j in range(1,257)}
                |{Q(i,j) for i in range(1,17) for j in range(1,33)})
    flags = [[],[],[]]
    for z in zs:
        for sign in (1,-1):
            a,b = margins(z,sign)
            for rows,ok in zip(flags,(a>0,b>0,min(a,b)>0)):
                if ok:
                    rows.append((sign,z,a,b))
    ends = margins(None,1)
    print("n",n,"degree",g,"distinct projected vertex polynomials",len(verts),
          "leading minima raw/fractional",str(ends[0]),str(ends[1]))
    for tag,rows in zip(("integer pair budget","fractional fixed-largest relaxation","both"),flags):
        groups = [list(v) for _,v in groupby(rows,key=lambda x:x[0])]
        signs = [v[0][0] for v in groups]
        expect = [(-1)**j for j in range(g+1)]
        if len(signs)==g and signs==expect[:-1]:
            groups.append([])
            signs = expect
        if signs!=expect:
            print(tag,"grid sign groups",[(grp[0][0],str(grp[0][1]),str(grp[-1][1]))
                                          for grp in groups if grp])
            continue
        picks = [min(grp,key=lambda v:(max(v[1].numerator,v[1].denominator),
                                        v[1].denominator,v[1].numerator))
                 for grp in groups[1:g]]
        print(tag,"separator magnitudes",*[str(v[1]) for v in picks])
        if tag=="both" or n==14:
            print("  minima (raw, fractional) at zero, cleared separators, leading:",
                  [(str(a),str(b)) for a,b in
                   [margins(Q(0),1)]+[(v[2],v[3]) for v in picks]+[ends]])
    print(flush=True)
```
