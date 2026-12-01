```python
import tempfile

extension = r'''
exec(open("/tmp/dual_chow_gain_wuu7efa7.py").read())
from math import gcd
from time import monotonic

@cache
def canon(g):
    n,m=g
    if n<=6: return canonical[g]
    adj=[sum(1<<j for j in range(n) if j!=i and m&bit(i,j)) for i in range(n)]
    def labels(mask):
        while mask:
            z=mask & -mask
            yield z.bit_length()-1
            mask-=z
    def search(cells):
        while True:
            new=[]
            for C in cells:
                bins={}
                for i in labels(C):
                    sig=tuple((adj[i]&S).bit_count() for S in cells)
                    bins[sig]=bins.get(sig,0)|(1<<i)
                new.extend(bins[s] for s in sorted(bins))
            if len(new)==len(cells): break
            cells=new
        for k,C in enumerate(cells):
            reps=[]
            for i in labels(C):
                if not any((adj[j]^adj[i]) & ~((1<<i)|(1<<j)) == 0 for j in reps):
                    reps.append(i)
            if len(reps)>1:
                return min(search(cells[:k]+[1<<i,C^(1<<i)]+cells[k+1:]) for i in reps)
        p=[i for C in cells for i in labels(C)]
        return sum(bit(i,j) for i,j in combinations(range(n),2) if adj[p[i]]>>p[j]&1)
    return n,search([(1<<n)-1])

def trim(p):
    while p and not p[-1]: p.pop()
    return p

def primitive(p):
    trim(p)
    g=0
    for b in p: g=gcd(g,b)
    return [b//g for b in p] if g>1 else p

def sturm(g):
    P=primitive(list(g))
    seq=[P,primitive([i*P[i] for i in range(1,len(P))])]
    while seq[-1]:
        a=seq[-2][:]
        b=seq[-1]
        while a and len(a)>=len(b):
            shift=len(a)-len(b)
            c=a[-1]*(1 if b[-1]>0 else -1)
            a=[v*abs(b[-1]) for v in a]
            for i,v in enumerate(b): a[shift+i]-=c*v
            primitive_a=primitive(a)
            a=primitive_a
        seq.append([-v for v in a])
    seq.pop()
    def variations(s):
        s=[v for v in s if v]
        return sum((a>0)!=(b>0) for a,b in zip(s,s[1:]))
    v=variations([(-1)**(len(p)-1)*p[-1] for p in seq])
    w0=variations([p[0] for p in seq])
    return len(P)-len(seq[-1]),v,w0

def cubic_disc(a,b,c,e):
    return b*b*c*c-4*a*c**3-4*b**3*e-27*a*a*e*e+18*a*b*c*e

def rows_of(ps):
    K=set().union(*(p.keys() for p in ps))
    return {k:tuple(p.get(k,0) for p in ps) for k in K}

magnitudes=[Fraction(i,16) for i in range(1,33)]+[Fraction(i,4) for i in range(9,33)]+[Fraction(10),Fraction(16)]
def separator(rows,z,sgn):
    h=len(rows[0,0])-1
    v=[(-z.numerator)**i*z.denominator**(h-i) for i in range(h+1)]
    for k,row in rows.items():
        s=sgn*sum(x*y for x,y in zip(row,v))
        if s<0 or (s==0 and k==(0,0)): return False
    return True

def shapes(n):
    pairs=list(combinations(range(n),2))
    match=[(2*i,2*i+1) for i in range(n//2)]
    cases={'empty':[], 'one':[(0,1)], 'wedge':[(0,1),(1,2)],
           'path':[(i,i+1) for i in range(n-1)],'cycle':[(i,(i+1)%n) for i in range(n)],
           'star':[(0,i) for i in range(1,n)],'matching':match,'two_edges':match[:2]}
    for k in range(3,n): cases['clique'+str(k)]=list(combinations(range(k),2))
    out={}
    allbits=(1<<len(pairs))-1
    for name,e in cases.items():
        g=graph(n,e)
        out.setdefault(canon(g),name)
        out.setdefault(canon((n,allbits^g[1])),'complement_'+name)
    return out
'''
with tempfile.NamedTemporaryFile(mode="w",prefix="dual_gain_ext_",suffix=".py",delete=False) as f:
    f.write(extension)
    print("extension",f.name,flush=True)
exec(extension)

grid=(1,2,3,6,16,128,4096)
for n in (7,8):
    start=monotonic()
    family=shapes(n)
    common=[set(magnitudes),set(magnitudes)]
    margins=[]
    certificates=set()
    undecided=[]
    for g,name in family.items():
        ps=gamma(g)
        rows=rows_of(ps)
        tests=[{z for z in magnitudes if separator(rows,z,s)} for s in (-1,1)]
        for i in range(2): common[i]&=tests[i]
        if not any(a<b for a in tests[0] for b in tests[1]): undecided.append(name)
        best=None
        for d0 in grid:
            for u0 in grid:
                coeff=tuple(val(p,d0,u0) for p in ps)
                assert min(coeff)>0
                sqdeg,v,w0=sturm(coeff)
                certificates.add((sqdeg,v,w0))
                if v-w0<sqdeg:
                    print("CANDIDATE",n,name,edges(g),d0,u0,coeff,(sqdeg,v,w0),flush=True)
                    raise SystemExit
                a,b,c,e=coeff
                ratio=Fraction(cubic_disc(*coeff),b*b*c*c)
                if d0>=2 and u0>=2 and (best is None or ratio<best[0]):
                    best=ratio,d0,u0,coeff
        margins.append((*best,name))
    print("rank",n,"graphs",len(family),"grid Sturm (sqdeg,V-inf,V0)",certificates,
          "uncertified over infinite quadrant",undecided,"seconds",round(monotonic()-start,2),flush=True)
    for sign,zz in zip(('-', '+'),common):
        print("common sign",sign,"at negative magnitudes",list(map(str,sorted(zz))),flush=True)
    for rat,d0,u0,coeff,name in sorted(margins)[:3]:
        print("smallest normalized cubic discriminant",name,str(rat),"d,u",d0,u0,"G",coeff,flush=True)
```
