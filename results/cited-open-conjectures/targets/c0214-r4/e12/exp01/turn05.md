```python
from fractions import Fraction
from math import comb, factorial
from time import monotonic

# Independent full-polynomial check of the turn-4 candidate. In that run
# the (2,96) arm needs D=2*(b+98)-1, but tail had only 2*(b+96)-1 entries.
# zip silently discarded the last four derivative weights.
def certify(L, M, e, h):
    s = L[0]+e
    la = tuple(range(s+h,s,-1))+(s,s-1)+L[2:]
    mu = tuple(range(s+h-2,s-2,-1))+M
    r,k = len(la),len(mu)
    assert r-k == 3
    n = sum(la)-sum(mu)
    C = [[1]]
    for i in range(1,n+r+la[0]+4):
        old = C[-1]
        C.append([1]+[a+b for a,b in zip(old,old[1:])]+[1])
    def paths(dx,dy):
        return C[dx+dy][dx] if min(dx,dy)>=0 else 0
    def dot(x,y):
        return sum(a*b for a,b in zip(x,y))
    # Free diagonal source (1,y), with z=t+r-1-y. The row of path counts
    # to every sink is independent of t when indexed by z.
    raw = [[paths(x-1,z-(r-1-j)) for j,x in enumerate(la)]
           for z in range(n+4)]

    def count(t):
        # The h prepended fixed-source rows have entry C(t+1,i+2-j).
        # Their pivot columns 2,...,h+1 have unit triangular determinant.
        # These two sequences give the remaining prefix kernel columns.
        f = [(-1)**j*C[t+j][j] for j in range(h+2)]
        g1 = [0]+f[:-1]
        g0 = [a+(t+1)*b for a,b in zip(f,g1)]
        def project(row):
            a = row[:h+2]
            return [dot(a,g0),dot(a,g1)]+row[h+2:]

        A = [project([paths(x-m,t-1+j-i-h) for j,x in enumerate(la)])
             for i,m in enumerate(M)]
        kk,rr = len(M),len(L)
        perm = list(range(rr))
        sign = prev = 1
        for i in range(kk):
            j = next(j for j in range(i,rr) if A[i][j])
            if j != i:
                for a in A:
                    a[j],a[i] = a[i],a[j]
                perm[j],perm[i] = perm[i],perm[j]
                sign = -sign
            piv = A[i][i]
            for a in A[i+1:]:
                v = a[i]
                for j in range(i+1,rr):
                    x = piv*a[j]-v*A[i][j]
                    a[j],rem = divmod(x,prev)
                    assert rem==0
                a[i] = 0
            prev = piv
        det = prev
        ker = []
        for j in range(kk,rr):
            v = [0]*rr
            v[j] = det
            for i in range(kk-1,-1,-1):
                v[i],rem = divmod(-dot(A[i][i+1:],v[i+1:]), A[i][i])
                assert rem==0
            w = [0]*rr
            for u,x in zip(perm,v):
                w[u]=x
            ker.append(w)

        # Sum the three-row determinants over all distinct diagonal
        # sources, in order. Each such determinant counts nonintersecting
        # paths; their east-step heights minus row indices are the entries.
        a=b=c=ab=ac=bc=abc=0
        for row in raw[:t+2]:
            p = project(row)
            x,y,z = (dot(p,v) for v in ker)
            abc += x*bc-y*ac+z*ab
            ab,ac,bc = ab+x*b-y*a, ac+x*c-z*a, bc+y*c-z*b
            a,b,c = a+x,b+y,c+z
        ans,rem = divmod(sign*abc,det**2)
        assert rem==0 and ans>0
        return ans

    vals = [0]+[count(t) for t in range(1,n+2)]
    # Separate direct binary filling count by strict partition containment.
    v = {la[0]+1:1}
    for i,x in enumerate(la):
        lo = mu[i] if i<k else 0
        v = {j:sum(q for u,q in v.items() if not j or j<u)
             for j in range(lo,x+1)}
    assert vals[1]==1 and vals[2]==sum(v.values())
    diff = vals
    chain = []
    while diff:
        chain.append(diff[0])
        diff = [y-x for x,y in zip(diff,diff[1:])]
    assert chain.pop()==0 and len(chain)==n+1 and min(chain[1:])>0
    slope = sum((Fraction((-1)**(j-1)*x,j) for j,x in enumerate(chain) if j),Fraction())
    p, scale = [chain[-1]], 1
    for j in reversed(range(n)):
        scale *= j+1
        p = [scale*chain[j]-j*p[0]]+[x-j*y for x,y in zip(p,p[1:])]+[p[-1]]
    assert p[0]==0 and sum(p)==scale==factorial(n) and Fraction(p[1],scale)==slope
    print("core",L,M,"arms",(e,h),"n",n,"P(2)",vals[2],"maximal chains",chain[-1],
          "exact slope",slope,"negative degrees",[j for j,x in enumerate(p) if x<0],
          "positive degrees",sum(x>0 for x in p),flush=True)
    if min(p)<0:
        print("WITNESS lambda",la,"mu",mu,"c[0..n]",chain,flush=True)
    return slope

start = monotonic()
assert certify((5,4,2,1),(2,),2,2)==Fraction(8663,6126120)
L = (28,27,26,19,18,17,16,15,14,13,12,11,10,9,7,6,5,3)
M = (26,21,19,15,14,10,9,8,7,6,5,4,3,2,1)
certify(L,M,2,96)
print("seconds",round(monotonic()-start,1),flush=True)
```
