```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import gcd
from time import monotonic
from ctypes.util import find_library
from shutil import which
from sympy.polys.factortools import dup_zz_factor
from sympy.polys.domains import ZZ

print("available exact solvers:", {s:which(s) for s in ("Singular","z3","sage","Reduce","qepcad")},
      {s:find_library(s) for s in ("z3","flint","pari","gmp")},flush=True)

# Work over Z[t] by balanced Kronecker encoding. Every constructed polynomial
# is a determinant expression; the separately propagated l1 bound ensures
# the encoding is injective, including for all zero tests.
shift=96
base=1<<shift
half=base>>1
mask=base-1
class Pt(tuple):
    def __new__(cls,xyz,bound):
        assert bound<half
        v=super().__new__(cls,xyz);v.bound=bound
        return v
def cross(a,b):
    return Pt((a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]),2*a.bound*b.bound)
def dot(a,b):
    assert 3*a.bound*b.bound<half
    return sum(i*j for i,j in zip(a,b))
@lru_cache(120000)
def polynomial(v):
    ds=[]
    while v:
        a=v&mask
        if a>=half:a-=base
        ds.append(a);v=(v-a)>>shift
    if not ds:return ()
    g=gcd(*ds)
    if ds[-1]<0:g=-g
    return tuple(a//g for a in reversed(ds))
@lru_cache(160000)
def factors(f):
    if len(f)<=1:return frozenset()
    if len(f)==2:return frozenset([f])
    return frozenset(tuple(map(int,g)) for g,e in dup_zz_factor(list(f),ZZ)[1])
def fac(v):return factors(polynomial(v))
def bits(m):
    while m:
        a=m&-m;m-=a
        yield a.bit_length()-1
F=[(1,0,0),(0,1,0),(0,0,1),(1,1,1),(1,1,0),(1,0,1),(0,1,1)]
R=[Pt(q,1) for q in F]+[Pt((1+base,1,base),2)]
L={}
for a,b in combinations(R,2):
    l=cross(a,b);m=sum(1<<j for j,q in enumerate(R) if not dot(q,l))
    L.setdefault(m,l)
assert len(L)==14
# Omit t=infinity: it gives R7=R5. Exceptional finite t changing the
# red incidence type are outside this family stratum.
red_bad=set()
for a,b,c in combinations(R,3):
    f=dot(cross(a,b),c)
    if f:red_bad.update(fac(f))
D={}
for m,n in combinations(sorted(L),2):
    if m&n:continue
    q=cross(L[m],L[n])
    own=tuple(k for k,l in L.items() if not dot(q,l))
    if len(own)==2:D[m,n]=q
print("generic red lines",sorted(L),"double intersections",len(D),"red type excluded factors",sorted(red_bad),flush=True)

def analyze(H,J):
    p,u=D[H],D[J]; A=R+[p];S=sorted(set(L)-set(H+J))
    bad=set(red_bad)
    for x,O in ((p,H),(u,J)):
        for m,l in L.items():
            if m not in O:
                f=dot(x,l)
                if not f:return "invalid",None
                bad.update(fac(f))
    for r in R:
        f=dot(cross(u,p),r)
        if not f:return "invalid",None
        bad.update(fac(f))
    rays=[cross(u,q) for q in A]
    pencil=[cross(p,r) for r in R]
    V=[];rows=[];forb=[];cent=[]
    for n in S:
        row=0
        for j in bits(511^(n|J[0]|J[1])):
            q=cross(L[n],rays[j])
            fs=[dot(q,l) for l in pencil]+[dot(q,l) for h,l in L.items() if h!=n]
            fs.extend(dot(rays[j],a) for k,a in enumerate(A) if k!=j)
            if 0 in fs:continue
            forbidden=set().union(*(fac(f) for f in fs))-bad
            row|=1<<len(V);V.append((n,q));cent.append(j);forb.append(forbidden)
        if not row:return "empty",None
        rows.append(row)
    # Generic edges and all exceptional edges. No real roots are missed:
    # conjugate roots of an irreducible polynomial have identical incidence.
    # Testing nonreal factors too is harmless for exclusion.
    ids=[{} for _ in V]; special={}; exceptions=set()
    for i,k in combinations(range(len(V)),2):
        n,v=V[i];m,w=V[k]
        if n==m:continue
        if cent[i]==cent[k]:
            # Both lie on the same permitted anchor ray; all valid
            # specializations continue to have exactly this center.
            ids[i][k]=ids[k][i]=cent[i]
            continue
        l=cross(v,w)
        # For valid distinct rays and valid points, an endpoint's owned
        # red points and its ray center cannot own the joining line.
        opts=list(bits(511&~(m|n|(1<<cent[i])|(1<<cent[k]))))
        vs=[dot(l,A[j]) for j in opts]
        ident=[j for j,f in zip(opts,vs) if not f]
        if len(ident)>1:continue
        blocked=bad|forb[i]|forb[k]
        ev={}
        for j,f in zip(opts,vs):
            if f:
                for h in fac(f)-blocked:ev.setdefault(h,[]).append(j)
        if ident:
            ids[i][k]=ids[k][i]=ident[0]
            for h in ev:special.setdefault(h,[]).append((i,k,-1))
        else:
            for h,cc in ev.items():
                if len(cc)==1:
                    special.setdefault(h,[]).append((i,k,cc[0]))
                    exceptions.add(h)
    # A nongeneric completion must gain an edge; all other changes only
    # delete vertices or edges, never changing a surviving generic color.
    adj0=[sum(1<<k for k in row) for row in ids]
    def test(h):
        adj=adj0.copy()
        col=[d.copy() for d in ids]
        allowed=(1<<len(V))-1
        if h:
            for i,ff in enumerate(forb):
                if h in ff:allowed^=1<<i
            for i,k,c in special[h]:
                if c<0:
                    adj[i]&=~(1<<k);adj[k]&=~(1<<i)
                else:
                    adj[i]|=1<<k;adj[k]|=1<<i;col[i][k]=col[k][i]=c
        def rec(rr,avail,chosen,colors):
            if not rr:return chosen if colors==255 else None
            ix=min(range(len(rr)),key=lambda t:(avail&rr[t]).bit_count())
            other=rr[:ix]+rr[ix+1:]
            for k in bits(avail&rr[ix]):
                c=colors|((1<<cent[k])&255)
                for i in chosen:c|=(1<<col[k][i])&255
                sol=rec(other,avail&adj[k],chosen+(k,),c)
                if sol is not None:return sol
        return rec(rows,allowed,(),0)
    for h in [None,*sorted(exceptions)]:
        sol=test(h)
        if sol is not None:
            return "survivor",(h,[(V[i][0],cent[i]) for i in sol])
    return "excluded",len(exceptions)

# Exact projective symmetry of the entire red family: all permutations
# of the four frame vertices preserving {4,5}. Such maps permute the
# secant containing point 7, hence reparameterize its full projective line.
from itertools import permutations
def det(a,b,c):
    return sum(i*j for i,j in zip((a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]),c))
col7={z for z in combinations(range(7),3) if not det(*(F[i] for i in z))}
aut=[]
for a in permutations(range(4)):
    for b in permutations(range(4,7)):
        f=a+b+(7,)
        if {f[4],f[5]}!={4,5}:continue
        if all(tuple(sorted(f[i] for i in z)) in col7 for z in col7):aut.append(f)
def act(H,f):
    return tuple(sorted(sum(1<<f[i] for i in bits(m)) for m in H))
seen=set();cases=[]
for H in sorted(D):
    for J in sorted(D):
        if set(H)&set(J) or (H,J) in seen:continue
        orb={(act(H,f),act(J,f)) for f in aut}
        seen|=orb;cases.append((H,J,len(orb)))
print("family symmetries",len(aut),"ordered branches/orbits",len(seen),len(cases),flush=True)
start=monotonic();counts=Counter();orbits=Counter();strata=0
for ix,(H,J,w) in enumerate(cases):
    label,data=analyze(H,J)
    counts[label]+=w;orbits[label]+=1
    if label=="survivor":
        print("algebraic survivor",H,J,data,flush=True)
        break
    if label=="excluded":strata+=data
    if ix%20==0:print("orbit",ix,H,J,label,data,"seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>235:
        print("time slice ends, first untested orbit",ix+1,flush=True)
        break
print("exact branch counts",dict(counts),"orbits",dict(orbits),"exceptional factor graphs",strata,"of",len(cases),"orbits",flush=True)
```
