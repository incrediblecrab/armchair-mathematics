```python
from fractions import Fraction as Q
from functools import cache
from itertools import accumulate
from collections import Counter
from math import factorial, prod, lcm, gcd
import networkx as nx

def shapes(d, n, width):
    out = []
    for h in range(1 + (d // 3 if width == 3 else 0)):
        for k in range(1 + (d - 3*h)//2):
            a = (3,)*h + (2,)*k + (1,)*(d-3*h-2*k)
            if len(a) <= n:
                out.append(a + (0,)*(n-len(a)))
    return sorted(out, reverse=True)

@cache
def dom(a, b):
    return all(x >= y for x, y in zip(accumulate(a), accumulate(b)))

def covers(V):
    return [(i,j) for i,a in enumerate(V) for j,b in enumerate(V)
            if i < j and dom(a,b) and not any(dom(a,V[k]) and dom(V[k],b)
                                               for k in range(i+1,j))]

@cache
def hook(a,t):
    n = len(a)
    return prod(((n-i)*t+j)/(u-1-j+(1+sum(v>j for v in a[i+1:]))*t)
                for i,u in enumerate(a) for j in range(u))

def orbit(a):
    return factorial(len(a)) // prod(factorial(k) for k in Counter(a).values())

def target(V, lam, mu, t):
    ix = {a:i for i,a in enumerate(V)}
    # H_t off-diagonal row for a fixed representative monomial x^v.
    rows = []
    for v in V:
        row = Counter()
        for i in range(len(v)):
            for j in range(i+1,len(v)):
                for q in range(1,1+min(v[j],3-v[i])):
                    w = list(v)
                    w[i] += q
                    w[j] -= q
                    a = tuple(sorted(w,reverse=True))
                    if a in ix:
                        row[ix[a]] += 2*(w[i]-w[j])
        rows.append(row)

    def monic(a,t):
        E = [sum(u*(u-1+2*t*(len(v)-i-1)) for i,u in enumerate(v)) for v in V]
        p = [Q(0)]*len(V)
        h = ix[a]
        p[h] = Q(1)
        for j in range(h+1,len(V)):
            if dom(a,V[j]):
                p[j] = t*sum(c*p[k] for k,c in rows[j].items())/(E[h]-E[j])
        assert sum(c*orbit(v) for c,v in zip(p,V)) == hook(a,t)
        return p

    s = [monic(a,Q(1)) for a in V]
    p, q = monic(lam,t), monic(mu,t)
    residual = [u/hook(lam,t)-v/hook(mu,t) for u,v in zip(p,q)]
    b = []
    for j,a in enumerate(V):
        c = residual[j]
        b.append(c*hook(a,Q(1)))
        residual = [u-c*v for u,v in zip(residual,s[j])]
    assert not any(residual) and sum(b)==0
    return b

def scale(b):
    return lcm(*(x.denominator for x in b))

def short(a):
    return ''.join(str(v) for v in a if v)

def cover_test(V,b):
    edges = covers(V)
    L = scale(b)
    B = [int(x*L) for x in b]
    total = sum(max(x,0) for x in B)
    G = nx.DiGraph()
    for i,j in edges:
        G.add_edge(i,j,capacity=total)
    for i,x in enumerate(B):
        if x>0: G.add_edge('s',i,capacity=x)
        if x<0: G.add_edge(i,'t',capacity=-x)
    val,flow = nx.maximum_flow(G,'s','t')
    # Enumerate all nonempty proper upper sets in the target's lower ideal.
    sums = [sum(x for i,x in enumerate(B) if m>>i&1)
            for m in range(1,2**len(V)-1)
            if all(not (m>>j&1) or (m>>i&1) for i,j in edges)]
    assert (val==total) == (min(sums)>=0)
    cert = [(i,j,flow[i][j]) for i,j in edges if flow[i][j]]
    if val==total:
        assert all(sum(x for i,j,x in cert if i==k)-sum(x for i,j,x in cert if j==k)==B[k]
                   for k in range(len(V)))
    return val==total, len(sums), Q(min(sums),L), L, cert

def full_rays(W,d,n):
    cols, names = [], []
    def add(c,name):
        assert sum(c)==0
        if any(c):
            cols.append(c)
            names.append(name)
    for i,j in covers(W):
        c = [Q(0)]*len(W)
        c[i], c[j] = Q(1), Q(-1)
        add(c,(short(W[i]),short(W[j])))
    for k in range(1,min(n,d-1)+1):
        U = shapes(d-k,n,2)
        col_dim = hook((1,)*k+(0,)*(n-k),Q(1))
        def pieri(a):
            return [hook(v,Q(1))/(col_dim*hook(a,Q(1)))
                    if all(y-x in (0,1) for x,y in zip(a,v)) else Q(0) for v in W]
        for i,j in covers(U):
            u,v = pieri(U[i]),pieri(U[j])
            assert sum(u)==sum(v)==1
            add([x-y for x,y in zip(u,v)],(k,short(U[i]),short(U[j])))
    return cols,names

def exact_phase_one(cols,b):
    # Bland pivots; terminal artificial reduced costs give a separator if infeasible.
    m,p = len(b),len(cols)
    sign = [1 if x>=0 else -1 for x in b]
    T = [[sign[i]*a[i] for a in cols]+[Q(i==k) for k in range(m)]+[abs(b[i])]
         for i in range(m)]
    basis = list(range(p,p+m))
    red = [Q(j>=p)-sum(row[j] for row in T) for j in range(p+m)]
    while True:
        j = next((j for j,x in enumerate(red) if x<0),None)
        if j is None: break
        _,_,i = min((row[-1]/row[j],basis[i],i) for i,row in enumerate(T) if row[j]>0)
        piv = [x/T[i][j] for x in T[i]]
        for k,row in enumerate(T):
            if k!=i and row[j]:
                T[k] = [u-row[j]*v for u,v in zip(row,piv)]
        red = [u-red[j]*v for u,v in zip(red,piv)]
        T[i],basis[i] = piv,j
    if any(row[-1] for j,row in zip(basis,T) if j>=p):
        f = [sign[i]*(red[p+i]-1) for i in range(m)]
        f = [int(x*scale(f)) for x in f]
        g = gcd(*f)
        f = [x//g for x in f]
        dot = lambda a: sum(x*y for x,y in zip(f,a))
        assert min(map(dot,cols))>=0 and dot(b)<0
        return False,(f,dot(b),min(map(dot,cols)))
    sol = {j:row[-1] for j,row in zip(basis,T) if j<p and row[-1]}
    assert min(sol.values())>0 and all(sum(x*cols[j][i] for j,x in sol.items())==v
                                      for i,v in enumerate(b))
    return True,sol

for r in range(3,7):
    for n in (r+1,2*r):
        lam = (3,)+(2,)*(r-2)+(1,)+(0,)*(n-r)
        mu = (2,)*r+(0,)*(n-r)
        W = shapes(2*r,n,3)
        V = [a for a in W if dom(lam,a)]
        cols,names = full_rays(W,2*r,n)
        for t in (Q(3,2),Q(3)):
            b = target(V,lam,mu,t)
            ok,num,minimum,L,cert = cover_test(V,b)
            print("r,n,t",r,n,str(t),"proper_upsets",num,"min_mass",str(minimum),
                  "cover_feasible",ok,"full_ray_count",len(cols))
            if ok and (r,n,t) in [(3,6,Q(3,2)),(6,12,Q(3))]:
                print("cover_certificate: denominator",L,"edges",
                      [(short(V[i]),short(V[j]),x) for i,j,x in cert])
            if not ok:
                coords = dict(zip(V,b))
                bw = [coords.get(a,Q(0)) for a in W]
                yes,proof = exact_phase_one(cols,bw)
                if yes:
                    print("FULL MEMBER",[(names[j],str(x)) for j,x in proof.items()])
                else:
                    print("SEPARATOR in normalized Schurs",list(zip(map(short,W),proof[0])),
                          "target_value",str(proof[1]),"min_ray_value",str(proof[2]))
```
