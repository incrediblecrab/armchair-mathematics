```python
from itertools import product
from functools import lru_cache
from collections import Counter
from math import comb
from fractions import Fraction
from random import Random

# LLL: at wing i every incoming copy has a right mark, and only some
# outgoing copies have a left mark. The opportunity count is b_i+u_i,
# where u_i counts length-two walks among the left-INeligible copies.
seed=((0,3),(3,6),(0,6),(0,2),(3,5),(6,8))
factors=((1,4),(4,7),(1,7),(2,4),(5,7),(1,8))
def cross(e,f):
    a,b=e;c,d=f
    return a<c<b<d or c<a<d<b
assert not any(cross(e,f) for e in factors for f in factors)

@lru_cache(None)
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
def endpoints(r,h):
    return tuple(r[i]+h[i-1]-h[(i+1)%3] for i in range(3))
def charges(r,m,h):
    return tuple(r[i-1]+r[i]-m[i]-h[i] for i in range(3))

# Keep the edge loads h fixed. A length-two count t_i forces the
# length-zero count in group i-1 to be r_{i-1}-h_i+t_i.
# Every remaining factor couples only t_i and t_{i+1}.
def row(p,h,k,j):
    m=p[3:]; r=tuple(a+b for a,b in zip(p,m))
    E=endpoints(r,h); b=charges(r,m,h)
    if min(h+E)<0 or any(k[i]<0 for i in range(3) if i!=j): return []
    N=[range(max(0,h[i]-r[i-1]),min(r[i],h[i])+1) for i in range(3)]
    def local(i,t,u):
        return C(m[i],u)*C(r[i]-m[i],t-u)
    F={}
    for i in range(3):
        if i!=j:
            F[i]={t:sum(local(i,t,u)*C(b[i]+u,k[i])
                        for u in range(max(0,t-r[i]+m[i],-b[i]),min(t,m[i])+1))
                  for t in N[i]}
    T={}
    for i in range(3):
        v=(i+1)%3
        T[i]={t:{s:c for s in N[v] if (c:=C(r[i]-t,r[i]-h[v]+s))}
              for t in N[i]}
    v,w=(j+1)%3,(j+2)%3
    hist=Counter()
    for t in N[j]:
        wt=0
        for s,cs in T[j][t].items():
            if F[v][s]:
                wt+=cs*F[v][s]*sum(ca*F[w][a]*T[w][a].get(t,0)
                                    for a,ca in T[v][s].items())
        if wt:
            for u in range(max(0,t-r[j]+m[j]),min(t,m[j])+1):
                assert b[j]+u>=0
                hist[b[j]+u]+=wt*local(j,t,u)
    return [sum(c*C(o,q) for o,c in hist.items()) for q in range(max(hist,default=-1)+1)]

def one(p,h,A):
    r=tuple(u+v for u,v in zip(p,p[3:]))
    E=endpoints(r,h); k=tuple(a-e for a,e in zip(A,E))
    if min(k)<0: return 0
    f=row(p,h,k,0)
    return f[k[0]] if k[0]<len(f) else 0

def ptolemy(p,h,A):
    # Independent Ptolemy recurrence and truncated numerator convolution.
    import sympy as sp
    from collections import defaultdict
    S=sp.symbols('a0 a1 a2 x0 x1 x2')
    def edge(i,j):return tuple(sorted((i,j)))
    @lru_cache(None)
    def diag(e):
        i,j=e
        if j-i in (1,8):return sp.Integer(1)
        if e in seed:return S[seed.index(e)]
        k,l=next(f for f in seed if cross(e,f))
        return sp.cancel((diag(edge(i,k))*diag(edge(j,l))+diag(edge(i,l))*diag(edge(j,k)))/diag((k,l)))
    target=A+h; P={(0,)*6:1}
    for e,n in zip(factors,p):
        top,bot=sp.fraction(diag(e))
        assert bot==sp.prod(v for v,f in zip(S,seed) if cross(e,f))
        terms=sp.Poly(top,*S).terms()
        for _ in range(n):
            Q=defaultdict(int)
            for u,c in P.items():
                for v,d in terms:
                    z=tuple(a+b for a,b in zip(u,v))
                    if all(a<=b for a,b in zip(z,target)):Q[z]+=c*int(d)
            P=Q
    return P.get(target,0)

rng=Random(311005)
def layer(p,mode):
    m=p[3:];r=tuple(a+b for a,b in zip(p,m))
    z=[];t=[]
    for i,n in enumerate(r):
        if mode==0:
            s=rng.randrange(n+1); q=rng.randrange(n-s+1)
        elif mode==1:
            s=rng.randrange(min(3,n)+1); q=rng.randrange(n-s+1)
        elif mode==2:
            q=rng.randrange(min(3,n)+1); s=rng.randrange(n-q+1)
        else:
            q=rng.randrange(n+1); s=rng.randrange(min(4,n-q)+1)
            if i==mode%3:s,q=q,s
        z.append(s);t.append(q)
    h=tuple(r[i-1]-z[i-1]+t[i] for i in range(3))
    b=charges(r,m,h)
    u=tuple(rng.randint(max(0,t[i]-r[i]+m[i]),min(t[i],m[i])) for i in range(3))
    o=tuple(d+v for d,v in zip(b,u))
    return h,o
small=(1,2,1,2,1,2)
for _ in range(6):
    h,o=layer(small,rng.randrange(5))
    E=endpoints(tuple(a+b for a,b in zip(small,small[3:])),h)
    A=tuple(e+rng.randrange(v+1) for e,v in zip(E,o))
    assert one(small,h,A)==ptolemy(small,h,A)
print("LLL charge/trace formula: six independently reconstructed degree-9 coefficients matched Ptolemy.")

counts=Counter(); best={}
def record(label,p,h,A,j,L,M,R):
    if not L or not R:return
    counts[label]+=1; n,d=M*M,L*R
    if label not in best or n*best[label][1]<d*best[label][0]:
        den=tuple(sum(v for e,v in zip(factors,p) if cross(e,f)) for f in seed)
        center=tuple(v-w for v,w in zip(A+h,den))
        best[label]=(n,d,p,j,center,(L,M,R))
    if n<d:
        print("candidate",seed,factors,best[label],flush=True)
        for offset,expected in zip((-1,0,1),(L,M,R)):
            a=list(A);x=list(h)
            if j<3:a[j]+=offset
            else:x[j-3]+=offset
            assert ptolemy(p,tuple(x),tuple(a))==expected
        print("Ptolemy certified",flush=True);raise SystemExit

for p in [(3,5,4,8,7,9),(1,2,1,17,14,19),(11,3,7,2,19,9),
          (2,2,2,28,28,28),(13,17,11,13,17,11),(3,7,2,39,23,31)]:
    r=tuple(a+b for a,b in zip(p,p[3:]))
    for trial in range(120):
        h,o=layer(p,trial%7); E=endpoints(r,h); b=charges(r,p[3:],h)
        for tail in (False,True):
            k=tuple((max(0,g-rng.randrange(3)) if tail else rng.randrange(g+1)) for g in o)
            A=tuple(e+s for e,s in zip(E,k))
            for j in range(3):
                f=row(p,h,k,j)
                label="central, negative fixed charge" if min(b[(j+1)%3],b[(j+2)%3])<0 else "central, nonnegative fixed charges"
                for q in range(1,len(f)-1):
                    a=list(A);a[j]=E[j]+q
                    record(label,p,h,tuple(a),j,*f[q-1:q+2])
                    if f[q]**2*q*(len(f)-1-q)<f[q-1]*f[q+1]*(q+1)*(len(f)-q):
                        counts["central Newton failures"]+=1
                hh=list(h);hh[j]-=1
                L=one(p,tuple(hh),A);hh[j]+=2
                R=one(p,tuple(hh),A)
                M=f[k[j]] if k[j]<len(f) else 0
                record("outer",p,h,A,j+3,L,M,R)
print("Exact high-degree LLL tests:",dict(counts))
for key,(n,d,p,j,ctr,triple) in best.items():
    print(key,"minimum M^2/LR",Fraction(n,d),"powers, direction, Laurent center, triple:",p,j,ctr,triple)
```
