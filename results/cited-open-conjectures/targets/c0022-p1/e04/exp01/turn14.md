```python
from collections import Counter
from itertools import islice
import numpy as np
import sympy as S

# Complete small-order slice, including primitive graphs, with NO valency
# cutoff. At diameter >=5 the radius-two balls at opposite ends of a
# geodesic are disjoint. Since b1>=c2, k2>=k, so n>=2(1+2k).
N, D = 256, 12
x = S.symbols("x")
def P(f): return S.Poly(f, x, domain=S.QQ)
X, one = P(x), P(1)

def generate(k):
    def extend(b,c,a,sizes,total,fac,cap):
        h=len(b)
        for z in ((1,) if h==1 else range(c[-1],k+1)):
            size,rem=divmod(sizes[-1]*b[-1],z)
            nt=total+size
            if rem or nt>N: continue
            # Pack disjoint radius-h balls with centres 2h+1 apart along a geodesic.
            limit=min(cap,(2*h+1)*(N//nt)-1)
            for i,bi in enumerate(b):
                if bi<z:
                    limit=min(limit,i+h-1)
                    break
            if limit<max(5,h): continue
            if h==2 and 2*(a[1]+1)>k+z-1: continue
            f=fac[-1]*z
            if any(f%(fac[i]*fac[h-i]) for i in range(1,h//2+1)): continue
            for y in range(int(h<5), min(b[-1],k-z)+1):
                lim=limit
                for j,cj in enumerate(c):
                    if y<cj:
                        lim=min(lim,h+j-1)
                        break
                if y<z: lim=min(lim,2*h-1)
                if lim<max(5,h+bool(y)): continue
                ah=k-z-y
                if size*ah%2: continue
                B,C,A=b+(y,),c+(z,),a+(ah,)
                if h>=2:
                    t=ah+a[-1]-A[1]
                    w=b[-1]*z+a[-1]*(a[-1]-A[1])+c[-1]*b[-2]-k
                    vals=(z*c[-1],b[-2]*b[-1],t*z,t*b[-1],w)
                    if any(v<0 or v%C[2] for v in vals): continue
                if y:
                    yield from extend(B,C,A,sizes+(size,),nt,fac+(f,),lim)
                elif not nt*k%2:
                    yield B,C,A,sizes+(size,)
    yield from extend((k,),(0,),(0,),(1,),1,(1,),D)

def walks(rows):
    # For prime p, rotation of a closed p-walk gives tr(A^p)=tr(A)=0 mod p.
    # Pad the shell matrices only for this batch calculation.
    m=max(len(z[0]) for z in rows)
    b,c,a=[np.array([z[i]+(0,)*(m-len(z[i])) for z in rows],dtype=np.int32)
           for i in range(3)]
    n=np.array([sum(z[3]) for z in rows],dtype=np.int32)
    ids=np.arange(len(rows))
    for p in (13,17,19,23,29,31):
        if not len(ids): break
        v=np.zeros_like(a); v[:,0]=1
        for _ in range(p):
            w=a*v
            w[:,1:]+=c[:,1:]*v[:,:-1]
            w[:,:-1]+=b[:,:-1]*v[:,1:]
            v=w%p
        keep=(n*v[:,0])%p==0
        b,c,a,n,ids=b[keep],c[keep],a[keep],n[keep],ids[keep]
    return [rows[int(i)] for i in ids]

def certify(b,c,a,ns):
    d,k=len(a)-1,b[0]
    L=np.diag(a)+np.diag(b[:-1],1)+np.diag(c[1:],-1)
    old,M=np.eye(d+1,dtype=np.int64),L
    for i in range(1,d):
        v=L@M-a[i]*M-b[i-1]*old
        if np.any(v<0) or np.any(v%c[i+1]): return None
        old,M=M,v//c[i+1]
        if np.any(M.sum(1)!=ns[i+1]): return None
    if not np.array_equal(L@M-a[-1]*M,b[-2]*old): return None
    def det(start):
        p,q=P(0),one
        for i in range(start,d+1):
            p,q=q,(X-a[i])*q-(b[i-1]*c[i] if i>start else 0)*p
        return q
    char=det(0); tail=sum(ns)*det(1); derivative=char.diff()
    fac=char.factor_list()[1]
    total=0
    for f,mul in fac:
        assert mul==1
        g,v=tail.rem(f),derivative.rem(f)
        mult=g.LC()/v.LC()
        if not mult.is_Integer or mult<=0 or g!=mult*v: return None
        total+=int(mult)*f.degree()
    assert total==sum(ns)
    roots=char.intervals(eps=S.Rational(1,10**9))
    assert len(roots)==d+1 and roots[-1]==((k,k),1)
    (lo,hi),_=roots[-2]
    h=X-lo if lo==hi else next(f for f,_ in fac if f.count_roots(lo,hi))
    u=[one,X.mul_ground(S.Rational(1,k)).rem(h)]
    for i in range(1,d):
        u.append((((X-a[i])*u[i]-c[i]*u[i-1]).mul_ground(S.Rational(1,b[i]))).rem(h))
    assert ((X-a[d])*u[d]-c[d]*u[d-1]).rem(h).is_zero
    def sign(v):
        nonlocal lo,hi
        v=v.rem(h)
        if v.is_zero: return 0
        while True:
            l=t=S.Integer(0)
            for coeff in v.all_coeffs():
                g=l*lo,l*hi,t*lo,t*hi
                l,t=min(g)+coeff,max(g)+coeff
            if l>0: return 1
            if t<0: return -1
            lo,hi=h.refine_root(lo,hi,steps=6)
    assert all(sign(u[i]-u[i+1])>0 for i in range(d))
    z=[one-t for t in u]
    def cmp(i,j): return sign(i*i*z[j]-j*j*z[i])
    e=d if cmp(d,d-1)>=0 else d-1
    I=range(d//2+1,d-1)
    j=I[0]
    for i in I:
        if cmp(i,j)>0: j=i
    return (j,e,tuple((cmp(i,d-1),cmp(i,d)) for i in I),
            sign(1269*j*j*z[e]-1100*e*e*z[j]))

named={}
def add(name,b,c): named[tuple(b),tuple(c)]=name
for d in range(5,D+1):
    for q in (2,3):
        add(f"Hamming H({d},{q})",[(q-1)*(d-i) for i in range(d)],range(1,d+1))
    add(f"Johnson J({2*d},{d})",[(d-i)**2 for i in range(d)],[i*i for i in range(1,d+1)])
    if d%2:
        c=[(i+1)//2 for i in range(d+1)]
        add(f"middle-rank containment on [{d}]",[d//2+1-z for z in c[:-1]],c[1:])
for name,k,mu in [("Hoffman-Singleton",7,1),("Gewirtz",10,2),
                  ("M22 hexad graph",16,4),("Higman-Sims",22,6)]:
    add(f"bipartite double of {name}",[k,k-1,k-mu,mu,1],[1,mu,k-mu,k-1,k])
for name,b,c in [
    ("dodecahedron",[3,2,1,1,1],[1,1,1,2,3]),
    ("Biggs-Smith",[3,2,2,2,1,1,1],[1,1,1,1,1,1,3]),
    ("Foster",[3,2,2,2,2,1,1,1],[1,1,1,1,2,2,2,3]),
    ("split Cayley hexagon H(2), incidence",[3,2,2,2,2,2],[1,1,1,1,1,3]),
    ("split Cayley hexagon H(2), flags",[4,2,2,2,2,2],[1,1,1,1,1,2]),
]: add(name,b,c)

counts=Counter(); signs=Counter()
for k in range(3,(N-2)//4+1):
    it=generate(k)
    while batch:=list(islice(it,512)):
        counts["partial arrays"]+=len(batch)
        for b,c,a,ns in walks(batch):
            counts["trace sieve"]+=1
            out=certify(b,c,a,ns)
            if out is None: continue
            j,e,sg,cut=out
            signs.update(sg)
            counts["necessary-condition survivors"]+=1
            label=named.get((b[:-1],c[1:]))
            if label: counts["matched construction"]+=1
            print("n,k,d",sum(ns),k,len(a)-1,"|",label or "existence not used",
                  "| b,c",b[:-1],c[1:],"| best interior,endpoint",j,e,
                  "| versus Golay ratio",cut,flush=True)
print("All 5<=d<=12, n<=256, k>=3:",dict(counts),"signs",dict(signs))
print("k=2 adds the 16 cycles C_10 through C_25, already certified separately.")
```
