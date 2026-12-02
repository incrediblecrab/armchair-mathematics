```python
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="plane_chow_", dir=".")).resolve()
source = r'''
from functools import cache
from itertools import product, combinations, combinations_with_replacement
from math import comb, prod, gcd
from fractions import Fraction

@cache
def G(q,n,k):
    if k < 0 or k > n: return 0
    if k == 0 or k == n: return 1
    return G(q,n-1,k-1) + q**k * G(q,n-1,k)

@cache
def step(e, final=False):
    # Gamma coordinates of (-1)^(e+1) [e+1]_x, or [e]_x for a final edge.
    n = e - int(final)
    return tuple((-1)**(e+1+j)*comb(n-j,j) for j in range(n//2+1))

def axpy(dst, src, c=1):
    for j,x in enumerate(src): dst[j] += c*x

def muladd(dst, f, g, c=1):
    for i,x in enumerate(f):
        for j,y in enumerate(g): dst[i+j] += c*x*y

@cache
def branch_remainders(q,b):
    counts = {}
    for v in product(*(range(n+1) for n in b)):
        key = tuple(sorted(x for x in v if x))
        counts[key] = counts.get(key,0) + prod(G(q,n,k) for n,k in zip(b,v))
    return tuple((v,sum(b)-sum(v),s) for v,s in counts.items())

@cache
def B(q,D,b):
    # Suffix after a flat outside W. D and b are remaining dimensions.
    r = D+sum(b)
    assert r > 0
    result = list(step(r,True))
    groups = {}
    for v,Y,s in branch_remainders(q,b):
        for h in range(D+1):
            e = D-h+Y
            if not 0 < e < r: continue
            if e not in groups: groups[e] = [0]*((r-e-1)//2+1)
            axpy(groups[e], B(q,h,v), s*G(q,D,h)*q**(h*Y))
    for e,g in groups.items(): muladd(result, step(e), g)
    return tuple(result)

@cache
def C(q,D,b):
    # First edge from the terminal core flat must have positive branch projection.
    out = list(B(q,D,b))
    for u in range(1,D+1):
        muladd(out, step(u), B(q,D-u,b), -G(q,D,u))
    return tuple(out)

def affine(q,d,b):
    # Rank 0,1,2,3 prefix weights:
    # 1; p*k1; L*k2+I*k1^2; k3+(p+L)*k1*k2+I*k1^3.
    b = tuple(sorted(b))
    c0,c1,c2,c3 = (C(q,d-i,b) for i in range(4))
    a = list(c0)
    muladd(a, step(3), c3)
    p,l,i = ([0]*len(a) for _ in range(3))
    axpy(p,c1); muladd(p,step(2),c3)
    muladd(l,step(2),c2); muladd(l,step(2),c3)
    axpy(i,c2); axpy(i,c3)
    return tuple(map(tuple,(a,p,l,i))), c0

def specialize(rows,p,L,I):
    return tuple(a+p*b+L*c+I*d for a,b,c,d in zip(*rows))

@cache
def vertices(q):
    # Return distinct projected vertices (p,Lnum,Inum,den), including degeneracies.
    N=q*q+q+1
    triples=list(combinations(range(q+2),3))
    out=[]
    for p in range(3,N+1):
        z=set()
        m1=(q+1)*p
        m2=p*(p-1)+m1
        for a,b,c in triples:
            den=(b-a)*(c-b)*(c-a)
            A=(c-b)*(m2-(b+c)*m1+b*c*N)
            Bv=-(c-a)*(m2-(a+c)*m1+a*c*N)
            Cv=(b-a)*(m2-(a+b)*m1+a*b*N)
            if min(A,Bv,Cv)<0: continue
            L=sum(w for j,w in ((a,A),(b,Bv),(c,Cv)) if j>=2)
            I=sum(j*w for j,w in ((a,A),(b,Bv),(c,Cv)) if j>=2)
            g=gcd(den,gcd(L,I))
            z.add((p,L//g,I//g,den//g))
        assert z, (q,p)
        out.extend(sorted(z))
    return tuple(out)

def ev(f,n,d):
    # d^m f(-n/d), even if f has been padded to degree m.
    a=f[-1]; h=1
    for v in f[-2::-1]:
        h*=d
        a=h*v-n*a
    return a

@cache
def mesh(res,lo,hi):
    return tuple(sorted({Fraction((res+i)*2**max(e,0),res*2**max(-e,0))
                 for e in range(lo,hi+1) for i in range(res)}))

def separators(f,g):
    m=len(f)-1
    assert min(f[0],g[0],f[-1],g[-1])>0
    if m<2: return ()
    for res,lo,hi in ((4,-25,12),(16,-40,20),(64,-70,32)):
        runs=[]
        for t in mesh(res,lo,hi):
            a=ev(f,t.numerator,t.denominator)
            b=ev(g,t.numerator,t.denominator)
            s=(1 if a>0 else -1) if a*b>0 else 0
            if not runs or runs[-1][0]!=s: runs.append((s,[]))
            runs[-1][1].append(t)
        ans=[]
        for s,ts in runs:
            if s==(-1)**(len(ans)+1):
                ans.append(ts[len(ts)//2])
                if len(ans)==m-1: return tuple(ans)
    raise ArithmeticError(("endpoint grid did not certify",f,g))

def min_eval(row,V):
    a,b,c,d=row
    best=None; bestden=1; witness=None
    for p,L,I,k in V:
        val=(a+b*p)*k+c*L+d*I
        if best is None or val*bestden < best*k:
            best,bestden,witness=val,k,(p,L,I,k)
    return Fraction(best,bestden),witness

def test(q,d,b):
    rows,empty=affine(q,d,b)
    N=q*q+q+1
    full=specialize(rows,N,N,(q+1)*N)
    sep=separators(empty,full)
    rr=[tuple(v[0] for v in rows)]
    for j,s in enumerate(sep,1):
        rr.append(tuple((-1)**j*ev(v,s.numerator,s.denominator) for v in rows))
    rr.append(tuple(v[-1] for v in rows))
    minima=[min_eval(row,vertices(q)) for row in rr]
    return sep,minima,rows,empty

def tuples(r,d):
    for k in (2,3):
        for b in combinations_with_replacement(range(1,r-d),k):
            if sum(b)==r-d: yield b
'''
(work/"plane.py").write_text(source)
exec(compile(source, str(work/"plane.py"), "exec"))
print("WORK",work,flush=True)

# A subspace-core benchmark independent of the plane-vertex tests.
assert tuple(x+y for x,y in __import__("itertools").zip_longest(
    C(2,3,(1,2,3)), C(2,2,(1,2,3)), fillvalue=0)) == (
    32772096,1531581328,9353124676,10302822229,1092189087)

for q in (2,3,4,5,8):
    count=bad=0; smallest=None; first=None
    for r in range(9,15):
        for d in range(3,min(7,r-2)+1):
            for b in tuples(r,d):
                sep,mins,rows,empty=test(q,d,b)
                count+=1
                val=min(v for v,w in mins)
                if smallest is None or val<smallest: smallest=val
                if val<=0:
                    bad+=1
                    if first is None: first=(r,d,b,sep,mins)
                if (q,r,d,b)==(2,9,3,(1,2,3)):
                    print("SAMPLE affine rows, empty, |separators|, (minimum,witness):",
                          rows,empty,sep,mins,flush=True)
    print("q, projected vertices, parameter tuples, failures, min cleared margin, first failure:",
          q,len(vertices(q)),count,bad,smallest,first,flush=True)
```
