```python
from collections import Counter
import numpy as np
import sympy as S

# Cover primitive graphs as well as covers: every possible intersection array
# in this box is generated, not only arrays whose names are known offline.
NMAX, DMAX, KMAX = 4096, 12, 8
x = S.symbols("x")
def P(f): return S.Poly(f, x, domain=S.QQ)
X, one = P(x), P(1)

known = {}
def add(name,b,c): known[tuple(b),tuple(c)] = name
for name,b,c in [
    ("dodecahedron",[3,2,1,1,1],[1,1,1,2,3]),
    ("Biggs-Smith (cubic DR classification)",[3,2,2,2,1,1,1],[1,1,1,1,1,1,3]),
    ("Foster (cubic DR classification)",[3,2,2,2,2,1,1,1],[1,1,1,1,2,2,2,3]),
    ("Ivanov-Ivanov-Faradjev (990 vertices)",[7,6,4,4,4,1,1,1],[1,1,1,2,4,4,6,7]),
    ("bipartite double of Hoffman-Singleton",[7,6,6,1,1],[1,1,6,6,7]),
]:
    add(name,b,c)
for d in range(5,DMAX+1):
    for q in range(2,5):
        add(f"Hamming H({d},{q})",[(q-1)*(d-i) for i in range(d)],range(1,d+1))
    add(f"Odd: disjoint {d}-subsets of [{2*d+1}]",
        [d+1-(i+1)//2 for i in range(d)],[(i+1)//2 for i in range(1,d+1)])
    if d%2:
        c=[(i+1)//2 for i in range(d+1)]
        add(f"doubled Odd: middle ranks of [{d}]",[d//2+1-z for z in c[:-1]],c[1:])
for q in (2,3,4,5,7):
    add(f"split Cayley hexagon H({q}) incidence",[q+1]+[q]*5,[1]*5+[q+1])
    add(f"split Cayley hexagon H({q}) flag graph",[2*q]+[q]*5,[1]*5+[2])

def generate(k):
    # b is nonincreasing, c nondecreasing. Layer sizes and all geodesic
    # split counts c_1...c_h / ((c_1...c_i)(c_1...c_{h-i})) are integers.
    def extend(b,c,a,v,fac,order):
        h=len(b)
        for ch in ((1,) if h==1 else range(c[-1],k+1)):
            vh,rem=divmod(v*b[-1],ch)
            if rem or order+vh>NMAX: continue
            fh=fac[-1]*ch
            if any(fh%(fac[i]*fac[h-i]) for i in range(1,h//2+1)): continue
            for bh in range(0 if h>=5 else 1,min(b[-1],k-ch)+1):
                if bh and h==DMAX: continue
                ah=k-bh-ch
                if vh*ah%2: continue
                B,C,A=b+(bh,),c+(ch,),a+(ah,)
                if h>=2:
                    # Check all newly determined entries of
                    # A_2=(A^2-a_1 A-kI)/c_2 in the shell quotient.
                    t=A[-1]+A[-2]-A[1]
                    w=B[-2]*ch+A[-2]**2+C[-2]*B[-3]-A[1]*A[-2]-k
                    vals=(ch*C[-2], B[-3]*B[-2], t*ch, t*B[-2], w)
                    if any(z<0 or z%C[2] for z in vals): continue
                if bh:
                    yield from extend(B,C,A,vh,fac+(fh,),order+vh)
                else:
                    if any(B[i]<C[h-i] for i in range(h+1)): continue
                    if k*(order+vh)%2: continue
                    yield B,C,A,order+vh
    yield from extend((k,),(0,),(0,),1,(1,),1)

def intersections(b,c,a):
    d=len(b)-1
    L=np.diag(a)+np.diag(b[:-1],1)+np.diag(c[1:],-1)
    old,M=np.eye(d+1,dtype=np.int64),L
    shell=b[0]
    for i in range(1,d):
        v=L@M-a[i]*M-b[i-1]*old
        if np.any(v<0) or np.any(v%c[i+1]): return False
        old,M=M,v//c[i+1]
        shell=shell*b[i]//c[i+1]
        if np.any(M.sum(1)!=shell): return False
    return np.array_equal(L@M-a[-1]*M,b[-2]*old)

def cont(b,c,a,start):
    p,q=P(0),one
    for i in range(start,len(a)):
        p,q=q,(X-a[i])*q-(b[i-1]*c[i] if i>start else 0)*p
    return q

def spectrum(b,c,a,n):
    char=cont(b,c,a,0)
    tail=n*cont(b,c,a,1)
    deriv=char.diff()
    factors=char.factor_list()[1]
    total=0
    for f,m in factors:
        assert m==1
        z,w=tail.rem(f),deriv.rem(f)
        mult=z.LC()/w.LC()
        if not mult.is_Integer or mult<=0 or z!=w*mult: return None
        total+=int(mult)*f.degree()
    assert total==n
    return char,factors

def scores(b,c,a,char,factors):
    d,k=len(b)-1,b[0]
    intervals=char.intervals(eps=S.Rational(1,10**9))
    assert len(intervals)==d+1 and intervals[-1]==((k,k),1)
    (lo,hi),_=intervals[-2]
    h=X-lo if lo==hi else next(f for f,_ in factors if f.count_roots(lo,hi))
    u=[one,X.mul_ground(S.Rational(1,k)).rem(h)]
    for i in range(1,d):
        u.append((((X-a[i])*u[i]-c[i]*u[i-1]).mul_ground(S.Rational(1,b[i]))).rem(h))
    assert ((X-a[d])*u[d]-c[d]*u[d-1]).rem(h).is_zero
    def sign(v):
        nonlocal lo,hi
        v=v.rem(h)
        if v.is_zero: return 0
        while True:
            l=r=S.Integer(0)
            for coef in v.all_coeffs():
                corners=l*lo,l*hi,r*lo,r*hi
                l,r=min(corners)+coef,max(corners)+coef
            if l>0: return 1
            if r<0: return -1
            lo,hi=h.refine_root(lo,hi,steps=6)
    assert all(sign(u[i]-u[i+1])>0 for i in range(d))
    z=[one-t for t in u]
    def cmp(i,j): return sign(i*i*z[j]-j*j*z[i])
    e=d if cmp(d,d-1)>=0 else d-1
    I=range(d//2+1,d-1)
    j=I[0]
    for i in I:
        if cmp(i,j)>0: j=i
    num,den=j*j*z[e],e*e*z[j]
    return (j,e,tuple((cmp(i,d-1),cmp(i,d)) for i in I),
            sign(1269*num-1100*den),
            num.eval(lo)/den.eval(lo) if lo==hi else None)

allsigns=Counter()
stages=Counter()
kinds=Counter()
for k in range(3,KMAX+1):
    counts=Counter()
    for b,c,a,n in generate(k):
        counts["partial sieves"]+=1
        if not intersections(b,c,a): continue
        counts["intersection numbers"]+=1
        spec=spectrum(b,c,a,n)
        if spec is None: continue
        counts["multiplicities"]+=1
        d=len(b)-1
        label=known.get((b[:-1],c[1:]))
        anti=all(b[i]==c[d-i] for i in range(d) if i!=d//2)
        kind=("antipodal" if anti else "nonantipodal",
              "bipartite" if not any(a) else "nonbipartite")
        kinds[kind]+=1
        j,e,sgn,cut,ratio=scores(b,c,a,*spec)
        allsigns.update(sgn)
        if label: counts["matched construction"]+=1
        print("d,k,n",d,k,n,"|",label or "existence not used","|",kind,
              "| b,c",b[:-1],c[1:],"| best interior,endpoint",j,e,
              "| ratio vs 1100/1269",cut,"| rational ratio",ratio,
              "| STRICT REVERSAL" if (1,1) in sgn else "",flush=True)
    print("finished k",k,dict(counts),flush=True)
    stages.update(counts)
print("Box: all DR graphs, 3<=k<=8, 5<=d<=12, n<=4096")
print("Totals",dict(stages),"| types",dict(kinds),
      "| exact interior signs against d-1,d:",dict(allsigns))
```
