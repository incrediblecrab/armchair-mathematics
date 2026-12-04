```python
from fractions import Fraction
from functools import lru_cache
from itertools import accumulate
from math import ceil, lcm
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

B = ((5,3,3,1), (5,3,2,1), (9,4,4,3,3))
supports = (((3,4,2),(6,6,5)), ((3,5,3),(6,6,5)))
n = 14
V = [(i,j) for j in range(n+1) for i in range(j+1)]
I = [v for v in V if 0 < v[0] < v[1] < n]
ix = {v:k for k,v in enumerate(I)}

# h(i,j) = lambda's size in rows 1..j plus the number of skew
# entries <= i in those rows. Each row below encodes obtuse minus acute.
rh = []
for i,j in V:
    for (a,b),(c,d) in [((0,1),(1,1)), ((1,1),(1,0)), ((1,0),(0,-1))]:
        r = ((i+a,j+b),(i+c,j+d),(i,j),(i+a+c,j+b+d))
        if all(v in V for v in r):
            rh.append(r)
assert len(rh) == 3*n*(n-1)//2

def slack(h,r):
    a,b,c,d = r
    return h[a]+h[b]-h[c]-h[d]

def generator(p,q,k,m):
    return tuple(tuple(f(r) for r in range(1,m+1)) for f in (
        lambda r: int(r<=p), lambda r: int(r<=q),
        lambda r: int(r<=k)+int(r<=p+q-k)))

def ghive(p,q,k):
    # The unique column-Pieri tableau reads 1,2,...,q in row order.
    return {(i,j): min(p,j)+min(i,min(k,j)+max(0,min(q-k,j-p)))
            for i,j in V}

def boundary(tr):
    l,m,v = [list(accumulate((0,)+tuple(s))) for s in tr]
    assert l[-1]+m[-1] == v[-1]
    return {(i,j): (l[j] if i==0 else v[j] if i==j else l[-1]+m[i])
            for i,j in V if (i,j) not in ix}

pad = lambda s,m: tuple(s)+(0,)*(m-len(s))
RB = tuple(tuple(a for a in pad(s,7) for _ in range(2)) for s in B)
edge = boundary(RB)

def transpose(s):
    return tuple(sum(a>=k for a in s) for k in range(1,max(s)+1))

def lr_count(tr):
    l,mu,nu = tr
    l = pad(l,len(nu))
    assert sum(l)+sum(mu)==sum(nu) and all(a<=b for a,b in zip(l,nu))
    @lru_cache(None)
    def row(j,above,used):
        if j==len(nu):
            return int(used==mu)
        u = list(used)
        rev = []
        def cell(col,cap):
            if col<=l[j]:
                return row(j+1,tuple(reversed(rev)),tuple(u))
            lower = above[col-1-l[j-1]]+1 if j and col>l[j-1] else 0
            total = 0
            for x in range(lower,min(cap,j,len(mu)-1)+1):
                if u[x]==mu[x] or (x and u[x]>=u[x-1]):
                    continue
                u[x]+=1
                rev.append(x)
                total+=cell(col-1,x)
                rev.pop()
                u[x]-=1
            return total
        return cell(nu[j],len(mu)-1)
    return row(0,(),(0,)*len(mu))

def test(support):
    print("SUPPORT",support,flush=True)
    gs = [ghive(2*p,2*q,2*k) for p,q,k in support]
    for g,(p,q,k) in zip(gs,support):
        assert all(g[v]==z for v,z in boundary(generator(2*p,2*q,2*k,n)).items())
        assert min(slack(g,r) for r in rh)>=0
    W = {v:sum(g[v] for g in gs) for v in V}
    sw = [slack(W,r) for r in rh]
    rows = []
    rhs = []
    for r,w in zip(rh,sw):
        if w: continue
        row = []
        b = 0
        for v,s in zip(r,(1,1,-1,-1)):
            if v in ix: row.append((ix[v],s))
            else: b-=s*edge[v]
        if row:
            rows.append(row)
            rhs.append(b)
        else:
            assert b<=0
    D = len(I)
    A = np.zeros((len(rows),D),dtype=int)
    for k,row in enumerate(rows):
        for j,s in row: A[k,j]=s
    An = csr_matrix(-A)
    bn = -np.array(rhs)
    # LP only proposes dual multipliers. No floating bound or solver
    # infeasibility status is used in the exhaustive integer search.
    def lower(j,sign):
        obj = np.zeros(D,dtype=int)
        obj[j] = sign
        sol = linprog(obj,A_ub=An,b_ub=bn,bounds=(None,None),method="highs-ds")
        assert sol.success, sol.message
        y = [(k,Fraction(float(-z)).limit_denominator(10**6))
             for k,z in enumerate(sol.ineqlin.marginals) if abs(z)>1e-10]
        den = lcm(*(f.denominator for _,f in y))
        coeff = [0]*D
        value = 0
        for k,f in y:
            a = int(f*den)
            assert a>=0
            value+=a*rhs[k]
            for i,s in rows[k]: coeff[i]+=a*s
        assert coeff==[den*int(z) for z in obj]
        return ceil(Fraction(value,den))
    lo = [lower(j,1) for j in range(D)]
    hi = [-lower(j,-1) for j in range(D)]
    print("tight rhombi",sw.count(0),"of",len(rh),
          "integer-box widths",{z:sum(b-a==z for a,b in zip(lo,hi))
                                for z in sorted(set(b-a for a,b in zip(lo,hi)))},
          flush=True)
    ans = []
    nodes = 0
    def dfs(L,U):
        nonlocal nodes
        nodes+=1
        if any(a>b for a,b in zip(L,U)): return
        while True:
            changed = False
            for row,b in zip(rows,rhs):
                room = sum(U[j] if s==1 else -L[j] for j,s in row)-b
                if room<0: return
                for j,s in row:
                    if U[j]-L[j]>room:
                        if s==1: L[j]=U[j]-room
                        else: U[j]=L[j]+room
                        changed=True
            if not changed: break
        varying = [j for j in range(D) if L[j]<U[j]]
        if not varying:
            assert all(sum(s*L[j] for j,s in row)>=b for row,b in zip(rows,rhs))
            ans.append(tuple(L))
            return
        j = min(varying,key=lambda j:U[j]-L[j])
        for z in range(L[j],U[j]+1):
            a,c=L.copy(),U.copy()
            a[j]=c[j]=z
            dfs(a,c)
            if len(ans)==7: return
    dfs(lo,hi)
    assert len(set(ans))==len(ans)
    print("offsets",len(ans),"DFS nodes",nodes,"exhausted",len(ans)<7,flush=True)
    translations = []
    for x in ans:
        h = dict(edge)
        h.update(zip(I,x))
        sx = [slack(h,r) for r in rh]
        assert all(a>=0 for a,b in zip(sx,sw) if b==0)
        t = max([0]+[-(a//b) for a,b in zip(sx,sw) if b>0])
        assert all(a+t*b>=0 for a,b in zip(sx,sw))
        translations.append(t)
    print("least nonnegative equal translations",translations)
    t = max([1]+translations)
    G = [generator(*s,7) for s in support]
    tr = tuple(transpose(tuple(a+t*sum(g[k][j] for g in G)
                               for j,a in enumerate(pad(s,7))))
               for k,s in enumerate(B))
    print("t",t,"transposed triple",tr,"base LR count",lr_count(tr),flush=True)
    if ans:
        print("first offset, internal entries in (j,i) order:",ans[0])
        print("other offsets as changes ((i,j),delta):",
              [[(I[k],a-b) for k,(a,b) in enumerate(zip(x,ans[0])) if a!=b]
               for x in ans[1:]],flush=True)

for support in supports:
    test(support)
```
