```python
import tempfile, pathlib, sys
work = pathlib.Path(tempfile.mkdtemp(prefix="nodal_edge_"))
print("WORK", work, flush=True)
(work/"edgecalc.py").write_text(r'''
import math, itertools, functools, pickle, pathlib, collections
import numpy as np
import sympy as sp

W = pathlib.Path(__file__).parent
B = 40
T = 1 << B
MASK = T-1
S = 1 << 38
X = sp.Symbol("x")

# Encode the matching numbers m_j as sum m_j 2^(40j).
# No carry is possible: even the final joins have at most 33 edges.
def coeff(f):
    a = []
    while f:
        a.append((f & MASK) * (-1 if len(a)%2 else 1))
        f >>= B
    return a

def char(f, n):
    return sp.Poly.from_dict({(n-2*j,):v for j,v in enumerate(coeff(f))}, X, domain=sp.ZZ)

def top2(f, n, bits=82):
    q = char(f,n)
    out = []
    for (a,b),m in reversed(q.intervals(eps=sp.Rational(1,1<<bits))):
        out.extend([(a,b)]*m)
        if len(out)>=2:
            return out[:2]
    raise ArithmeticError("missing roots")

def gap(f,n):
    (a,b),(c,d)=top2(f,n)
    return a-d,b-c

def join(f,d,g,e):
    return f*g + T*d*e

def comet(n,k):
    l=n-2*k
    star=1+k*T
    f,d=star,1
    for _ in range(l-2):
        f,d=f+T*d,f
    return join(f,d,star,1)

def bounds():
    U={}; best={}
    for n in range(21,35):
        rows=[(*gap(comet(n,k),n),k) for k in range((n-2)//2+1)]
        a,b,k=min(rows,key=lambda row:row[1])
        assert all(b<c for c,d,j in rows if j!=k)
        U[n]=int(sp.ceiling(S*b))
        best[n]=(a,b,k)
    return U,best

@functools.lru_cache(maxsize=600000)
def radius(f):
    # Return integer endpoints for S*rho. Floating point proposes only;
    # exact signs prove existence, and positive Taylor coefficients at
    # the upper endpoint prove that no larger positive root was missed.
    c=coeff(f)
    if len(c)==1: return 0,0
    z=max(np.roots(c).real) if len(c)>2 else -c[1]
    mid=round(S*math.sqrt(z))
    den=S*S
    for pad in (2,8,64,1024,32768):
        lo=max(0,mid-pad); hi=mid+pad
        def at(a,m):
            y=m*m; v=a[0]
            for i,t in enumerate(a[1:],1):
                v=v*y + (t << (76*i))
            return v
        if at(c,lo)>0 or at(c,hi)<0: continue
        dc=c
        while len(dc)>1:
            deg=len(dc)-1
            dc=[v*(deg-i) for i,v in enumerate(dc[:-1])]
            if at(dc,hi)<=0: break
        else:
            return lo,hi
    q=sp.Poly.from_list(c,gens=X)
    (a,b),_=q.intervals(eps=sp.Rational(1,S*S))[-1]
    return int(sp.floor(S*sp.sqrt(a))),int(sp.ceiling(S*sp.sqrt(b)))

# A rooted tree is a multiset of child trees. Keep exactly one preorder
# parenthesis word per rooted isomorphism type (1=open, 0=close).
def generate(h,pool):
    def rec(left,smin,imin,f,d,word):
        for s in itertools.chain(range(smin,left//2+1),(left,)):
            start=imin if s==smin else 0
            rows=pool[s]
            for i in range(start,len(rows)):
                g,e,w=rows[i]
                F=join(f,d,g,e); D=d*g
                u=(word<<(2*s))|w
                if s==left:
                    yield F,D,u<<1
                else:
                    yield from rec(left-s,s,i,F,D,u)
    if h==1: yield 1,1,2
    else: yield from rec(h-1,1,0,1,1,1)

def scan_small(h,pool,U):
    rows=list(generate(h,pool))
    expected=[0,1,1,2,4,9,20,48,115,286,719,1842,4766,12486,32973,87811,235381,634847]
    assert len(rows)==expected[h]
    ns=[n for n in U if 2*h<=n]
    umax=max(U[n] for n in ns)
    surv=[]
    counts=collections.Counter()
    for f,d,w in rows:
        a,b=radius(f)
        c,e=radius(f+T*d)
        if c-b>umax: continue
        surv.append((f,d,w,a,b,c,e))
        for n in ns:
            if c-b<=U[n]: counts[n]+=1
    print("h",h,"rooted",len(rows),"surviving (n,count)",sorted(counts.items()),flush=True)
    with (W/f"small{h}.pkl").open("wb") as file: pickle.dump(surv,file)
    return rows
''')
sys.path.insert(0,str(work))
import edgecalc as E
U,best=E.bounds()
print("n, unique comet k, certified gap upper numerator over 2^38:")
print([(n,best[n][2],U[n]) for n in U],flush=True)
with (work/"bounds.pkl").open("wb") as file: E.pickle.dump((U,best),file)
pool={}
for h in range(1,14):
    pool[h]=E.scan_small(h,pool,U)
with (work/"pool13.pkl").open("wb") as file: E.pickle.dump(pool,file)
```
