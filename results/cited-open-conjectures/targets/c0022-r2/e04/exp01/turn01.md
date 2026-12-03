```python
import sympy as s
from sympy import Matrix, Poly, QQ, Rational as Q
from collections import Counter

x = s.symbols("x")
def P(a):
    return Poly(a, x, domain=QQ)

sources = [
    ("Foster", [3,2,2,2,2,1,1,1], [1,1,1,1,2,2,2,3], 90),
    ("Ivanov-Ivanov-Faradzev", [7,6,4,4,4,1,1,1], [1,1,1,2,4,4,6,7], 990),
    ("Biggs-Smith", [3,2,2,2,1,1,1], [1,1,1,1,1,1,3], 102),
    ("Dodecahedron", [3,2,1,1,1], [1,1,1,2,3], 20),
    ("Desargues", [3,2,2,1,1], [1,1,2,2,3], 20),
    ("Tutte 12-cage", [3,2,2,2,2,2], [1,1,1,1,1,3], 126),
]
# In the bipartite double of a triangle-free strongly regular graph,
# the original distance-2 sphere occurs on both sides, at distances 2,3.
for name,k,mu,n in [
    ("Hoffman-Singleton",7,1,50), ("Gewirtz",10,2,56),
    ("M22",16,4,77), ("Higman-Sims",22,6,100),
]:
    sources.append(("bipartite double of "+name,
                    [k,k-1,k-mu,mu,1], [1,mu,k-mu,k-1,k], 2*n))

def layer_matrix(b,c):
    d=len(b)
    B=s.zeros(d+1)
    for h in range(d+1):
        left=c[h-1] if h else 0
        right=b[h] if h<d else 0
        if h: B[h,h-1]=left
        if h<d: B[h,h+1]=right
        B[h,h]=b[0]-left-right
    return B

def relations(b,c,n):
    d=len(b)
    B=layer_matrix(b,c)
    layers=[s.Integer(1)]
    for h in range(d):
        layers.append(layers[-1]*b[h]/c[h])
    assert sum(layers)==n and all(v.is_Integer for v in layers)
    M=[s.eye(d+1),B]
    for h in range(1,d):
        M.append((B*M[h]-B[h,h]*M[h]-b[h-1]*M[h-1])/c[h])
    for j,J in enumerate(M):
        assert all(v.is_Integer and v>=0 for v in J)
        assert all(sum(J.row(h))==layers[j] for h in range(d+1))
        assert all(J[0,h]==(layers[j] if h==j else 0) for h in range(d+1))
    return M

def merge(J):
    n=J.rows
    groups=[(0,)]
    unseen=set(range(1,n))
    while unseen:
        nxt=tuple(sorted(h for h in unseen if any(J[t,h]>0 for t in groups[-1])))
        if not nxt: return "disconnected",None
        groups.append(nxt)
        unseen.difference_update(nxt)
    rows=[]
    for group in groups:
        counts={tuple(sum(J[h,t] for t in target) for target in groups)
                for h in group}
        if len(counts)!=1: return "not DR",None
        rows.append(counts.pop())
    return groups,Matrix(rows)

def spectrum(B):
    factors=P(B.charpoly(x).as_expr()).factor_list()[1]
    roots=[]
    for f,m in factors:
        assert m==1
        for (lo,hi),mult in f.intervals(eps=Q(1,2**40)):
            assert mult==1
            roots.append((lo,hi,f))
    roots.sort(key=lambda t:t[0])
    assert len(roots)==B.rows and all(a[1]<b[0] for a,b in zip(roots,roots[1:]))
    assert roots[-1][0]==roots[-1][1]==sum(B.row(0))
    return roots[-2]

def test(B):
    D=B.rows-1
    lo,hi,f=spectrum(B)
    def red(p): return p.rem(f)
    def sign(p):
        p=red(p)
        if p.is_zero: return 0
        a,b=lo,hi
        while True:
            l=r=0
            for v in p.all_coeffs():
                corners=(l*a,l*b,r*a,r*b)
                l,r=min(corners)+v,max(corners)+v
            if l>0: return 1
            if r<0: return -1
            assert a<b
            a,b=f.refine_root(a,b,eps=(b-a)/4)
    one=P(1)
    X=P(x)
    u=[one]
    for h in range(D):
        p=(X-P(B[h,h]))*u[h]
        if h: p-=u[h-1]*B[h,h-1]
        u.append(red(p.mul_ground(1/B[h,h+1])))
    assert red((X-P(B[D,D]))*u[D]-u[D-1]*B[D,D-1]).is_zero
    v=[red(one-t) for t in u]
    assert all(sign(t)==1 for t in v[1:])
    I=list(range(D//2+1,D+1))
    def cmp(i,e): return sign(v[e]*i**2-v[i]*e**2)
    signs={i:(cmp(i,D-1),cmp(i,D)) for i in I[:-2]}
    winners=[i for i in I if all(cmp(i,e)>=0 for e in I)]
    scores=[red(v[1]*i**2*v[i].invert(f)).as_expr() for i in I]
    return (f.as_expr(), (lo,hi)),scores,signs,winners

tot=Counter()
for name,b,c,n in sources:
    print("\nSOURCE",name, b,c,flush=True)
    cats=[]
    for j,J in enumerate(relations(b,c,n)[1:],1):
        tot["relations"]+=1
        groups,B=merge(J)
        if B is None:
            cats.append((j,groups))
            tot[groups]+=1
            continue
        D=B.rows-1
        if D<5:
            cats.append((j,"DR D="+str(D)))
            tot["DR D<5"]+=1
            continue
        tot["DR D>=5"]+=1
        th,T,signs,winners=test(B)
        hits=[i for i,v in signs.items() if v==(1,1)]
        tot["hits"]+=len(hits)
        print("j",j,"groups",groups,"theta=(minimal polynomial, isolator)",th,
              "eligible T",T,"interior signs vs (D-1,D)",signs,
              "max at",winners,"HITS",hits,flush=True)
    print("other j:",cats)
print("\nTOTAL",dict(tot))
```
