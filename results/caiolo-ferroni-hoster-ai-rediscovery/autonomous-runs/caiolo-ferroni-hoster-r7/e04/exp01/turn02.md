```python
from functools import cache
from math import comb
from time import monotonic
import sympy as sp

# Independent kernel inversion. Z[i][j] counts target flats of type j
# above ONE source of type i. Equal quotient graphs give equal rows,
# so multiplication, inversion, and interval reversal all descend.
@cache
def blocks(p, q, k, w):
    # Partition p left, q right, k universal labelled vertices into w
    # connected blocks, none a singleton of an original color. Choose
    # the block of one distinguished vertex, not an EGF coefficient.
    if min(p,q,k,w) < 0 or w > k+min(p,q):
        return 0
    if w == 0:
        return int(p+q+k == 0)
    if k:
        return sum(comb(k-1,z)*comb(p,i)*comb(q,j)*blocks(p-i,q-j,k-z-1,w-1)
                   for z in range(k) for i in range(p+1) for j in range(q+1))
    return sum(comb(p-1,i-1)*comb(q,j)*blocks(p-i,q-j,0,w-1)
               for i in range(1,p+1) for j in range(1,q+1))

def compressed(a,b,r):
    assert a+b-1 >= r
    S = [(0,0,0,0)]
    for p in range(1,min(a,r-1)+1):
        for q in range(1,min(b,r-1)+1):
            for k in range(1,min(p,q)+1):
                n = p+q-k
                if n < r:
                    S.append((n,p,q,k))
    S.sort()
    R = [x[0] for x in S]+[r]
    top = len(S)
    Z = [{i:1} for i in range(top+1)]
    for i,(n,p,q,k) in enumerate(S):
        Z[i][top] = 1
        for j in range(i+1,top):
            m,u,v,w = S[j]
            if n<m and p<=u and q<=v:
                z = blocks(u-p,v-q,k,w)
                if z:
                    Z[i][j] = comb(a-p,u-p)*comb(b-q,v-q)*z
    return R,Z

def labelled(a,b,r):
    edges = [(i,a+j) for i in range(a) for j in range(b)]
    full = (1<<len(edges))-1
    flats = {}
    for mask in range(full+1):
        parent = list(range(a+b))
        def find(x):
            while parent[x] != x:
                x = parent[x]
            return x
        rank = 0
        for e,(u,v) in enumerate(edges):
            if mask>>e & 1 and (s:=find(u)) != (t:=find(v)):
                parent[s] = t
                rank += 1
        if rank<r:
            closed = sum(1<<e for e,(u,v) in enumerate(edges) if find(u)==find(v))
            flats[closed] = rank
    flats[full] = r
    S = sorted(flats,key=lambda f:(flats[f],f))
    return [flats[f] for f in S], [{j:1 for j,g in enumerate(S) if f&g==f} for f in S]

def kernel(R,Z):
    N = len(R)
    M = [{} for _ in R]
    H = [None]*N
    H[-1] = (1,)
    for i in reversed(range(N)):
        row = {i:1}
        for u,zu in Z[i].items():
            if i != u:
                for j,m in M[u].items():
                    row[j] = row.get(j,0)-zu*m
        M[i] = {j:m for j,m in row.items() if m}
        if i==N-1:
            continue
        rev = {j:[0]*(R[j]-R[i]+1) for j in Z[i] if j!=i}
        for u,m in M[i].items():
            e = R[u]-R[i]
            for j,z in Z[u].items():
                if j!=i:
                    rev[j][e] += m*z
        out = [0]*(R[-1]-R[i])
        for j,coeff in rev.items():
            delta = R[j]-R[i]
            assert sum(coeff)==0
            sign = (-1)**delta
            c = 0
            for e in range(delta):
                c -= sign*coeff[e]
                for h,v in enumerate(H[j]):
                    out[e+h] += c*v
        H[i] = tuple(out)
    return H[0]

def gamma(H):
    n = len(H)-1
    G = []
    for i in range(n//2+1):
        G.append(H[i]-sum(c*comb(n-2*j,i-j) for j,c in enumerate(G)))
    assert all(H[i]==sum(c*comb(n-2*j,i-j) for j,c in enumerate(G) if 0<=i-j<=n-2*j)
               for i in range(n+1))
    return tuple(G)

def variations(signs):
    return sum(a!=b for a,b in zip(signs,signs[1:]))

def sturm(c):
    x = sp.Symbol('x')
    p = sp.Poly.from_list(c[::-1],x,domain=sp.ZZ)
    q = p.diff()
    neginf,zero = [],[]
    while not p.is_zero:
        neginf.append((-1)**p.degree()*int(sp.sign(p.LC())))
        if p.TC():
            zero.append(int(sp.sign(p.TC())))
        if q.is_zero:
            break
        s = -p.prem(q)
        if q.LC()<0 and (p.degree()-q.degree()+1)%2:
            s = -s
        p,q = q,s.primitive()[1]
    return (len(c)-1-p.degree(),variations(neginf),variations(zero))

known = {
    (3,3,5):(31,357,175),
    (4,5,8):(3451,270349,1858799,1520748),
    (7,7,13):(116914351,125985730013,8230501015299,103894470243354,
              328676467435526,237841167761869,18463938548035),
}
start=monotonic()
for a,b,r in [(3,3,5),(2,5,5),(3,4,5),(2,5,6),(4,5,8),(7,7,13),(2,10**9,25)]:
    R,Z = compressed(a,b,r)
    H = kernel(R,Z)
    G = gamma(H)
    if (a,b,r) in known:
        assert G==known[a,b,r]
    if a*b<=12:
        R0,Z0 = labelled(a,b,r)
        assert H==kernel(R0,Z0)
        print("labelled flats", (a,b,r),len(R0))
    certificate = sturm(G)
    assert certificate==(len(G)-1,len(G)-1,0)
    print("a,b,r",a,b,r,"types",len(R),"gamma",G if r<=13 else (G[0],G[-1]),
          "gamma Sturm (sqfree degree,V(-inf),V(0))",certificate,
          "H" if r<=6 else "",H if r<=6 else "",
          "seconds",round(monotonic()-start,2),flush=True)
```
