```python
from pathlib import Path
p=Path("/tmp/dual_chow_ojbu5rdv/flags.py")
with p.open("a") as out: out.write(r'''
@lru_cache(None)
def product_paths(r,a,b):
    # For each flag of the product, its projections are flags with weakly increasing ranks.
    left=[];right=[];offs=[]
    def visit(i,j,m,n,rem):
        if not rem:
            left.append(m);right.append(n);return
        d=rem[0]
        for k in range(max(0,d-b+j),min(d,a-i)+1):
            u,v=i+k,j+d-k
            visit(u,v,m|(1<<(u-1) if 0<u<a else 0),n|(1<<(v-1) if 0<v<b else 0),rem[1:])
    for s in range(1<<(r-1)):
        offs.append(len(left))
        v=[0]+ranks(s)
        visit(0,0,0,0,tuple(j-i for i,j in zip(v,v[1:])))
    return np.array(offs),np.array(left),np.array(right)
def product(A,a,B,b,r=None):
    if r is None: r=a+b
    offs,l,h=product_paths(r,a,b)
    return np.add.reduceat(A[l]*B[h],offs)
def show(g):
    import sympy as sy
    x=sy.Symbol('x')
    h=sum(int(v)*x**j*(1+x)**(2*(len(g)-1)-2*j) for j,v in enumerate(g))
    poly=sy.Poly.from_list(list(reversed(g)),x)
    return poly.count_roots(-sy.oo,0),poly.degree(),sy.factor(h)
''')
exec(p.read_text())
assert np.all(product(uniform(3,3),3,uniform(3,3),3)==uniform(6,6))
from time import monotonic
start=monotonic()
for r in (5,6,7,8,9):
    cases=[]
    for a in range(2,r+1):
        for b in range(max(2,r-a),r+1):
            A=geometry(a,256)
            for name,B in [('pg256',geometry(b,256)),('pg2',geometry(b,2)),('uniform',uniform(b,512)),('free',uniform(b,b))]:
                g=gamma(product(A,a,B,b,r),r)
                sc=score(g)
                cases.append((sc,(a,b,name),g))
    sc,lab,g=min(cases,key=lambda v:v[0])
    print("truncated sums",r,sc,lab,g,round(monotonic()-start,1),flush=True)
    if sc<0 or (r in (5,6) and sc<1):
        print(show(g))
```

