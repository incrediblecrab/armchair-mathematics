```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from time import monotonic
import numpy as np
import sympy as sp
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
from sympy.combinatorics import Permutation, PermutationGroup

# Test all affine orbital schemes on invariant subquotients U/W of the
# 12-dimensional binary Golay cocode for each listed Mathieu subgroup.
# Splitting the distance relations can allow adjacency unions unavailable
# in the original metric scheme. No assumption of distance-transitivity.
start = monotonic()
E = tuple(range(24))
def perm(*cc):
    a = list(E)
    for c in cc:
        for i,j in zip(c,c[1:]+c[:1]): a[i-1]=j-1
    return tuple(a)
def mul(p,q): return tuple(p[j] for j in q)
def inv(p): return tuple(p.index(j) for j in E)
def PG(gg): return PermutationGroup([Permutation(list(v)) for v in gg])
g = perm(list(range(1,24)))
h = perm([3,17,10,7,9],[4,13,14,19,5],[8,18,11,12,23],[15,20,22,21,16])
z = perm([1,24],[2,23],[3,12],[4,16],[5,18],[6,10],[7,20],[8,14],
         [9,21],[11,17],[13,22],[15,19])
def subgroup(gg, target, obj):
    # obj is an unordered collection of masks, so one routine handles
    # marked points, Steiner blocks and complementary pairs.
    def image(p,C):
        return tuple(sorted(sum(1<<p[j] for j in E if w>>j&1) for w in C))
    obj=tuple(sorted(obj))
    Q=[obj]; U={obj:E}; schreier=[]
    for a in Q:
        for v in gg:
            b=image(v,a)
            t=mul(v,U[a])
            if b not in U: U[b]=t; Q.append(b)
            elif t!=U[b]: schreier.append((b,t))
    assert PG(gg).order()==target*len(Q)
    H=None; out=[]
    for b,t in schreier:
        v=mul(inv(U[b]),t)
        p=Permutation(list(v))
        if p.is_identity or (H is not None and H.contains(p)): continue
        out.append(v); H=PG(out)
        if H.order()==target: return out
    raise AssertionError("stabilizer generators incomplete")

def basis(rows):
    a={}
    for v in rows:
        t=int(v)
        while t:
            i=t.bit_length()-1
            if i not in a:
                a[i]=t
                break
            t^=a[i]
    for i in sorted(a):
        for j in a:
            if j>i and a[j]>>i&1: a[j]^=a[i]
    return tuple(a[j] for j in sorted(a,reverse=True))
def red(t,B):
    for u in B: t=min(t,t^u)
    return t
def span(B):
    v=[0]
    for b in B: v.extend([t^b for t in v])
    return v

codebasis=basis([(0xc75<<j) | (((0xc75<<j).bit_count()%2)<<23) for j in range(12)])
code=span(codebasis)
assert len(code)==4096 and Counter(w.bit_count() for w in code)=={0:1,8:759,12:2576,16:759,24:1}
pos=[j for j in E if j not in {v.bit_length()-1 for v in codebasis}]
def coord(v):
    t=red(v,codebasis)
    return sum(((t>>j)&1)<<i for i,j in enumerate(pos))
steps=[coord(1<<i) for i in E]
def linear(p):
    M=np.zeros(4096,np.int32)
    for i,j in enumerate(pos):
        M[1<<i:2<<i]=M[:1<<i]^steps[p[j]]
    assert sorted(M)==list(range(4096)) and all(M[steps[i]]==steps[p[i]] for i in E)
    return M

m24=[g,h,z]; m23=[g,h]
m22=subgroup(m23,443520,(1<<22,))
m22a=subgroup(m24,887040,((1<<22)|(1<<23),))
D=min(w for w in code if w.bit_count()==12)
F=(1<<24)-1
m12=subgroup(m24,95040,(D,))
m12a=subgroup(m24,190080,(D,F^D))
m11=subgroup(m12,7920,(D&-D,))
m21=subgroup(m22,20160,(1<<21,))
octad=min(w for w in code if w.bit_count()==8)
octstab=subgroup(m24,322560,(octad,))
groups=[("M24",m24),("M23",m23),("M22:2",m22a),("M22",m22),
        ("M12:2",m12a),("M12",m12),("M11",m11),("PSL2(23)",[g,z]),
        ("octad stabilizer",octstab),("M21",m21)]
assert PG([g,z]).order()==6072
print("Cocode packing: free ambient positions (zero-based)",pos,
      "dodecad",hex(D),"octad",hex(octad),flush=True)

def orbits(pp):
    v=np.stack(pp,axis=1)
    ptr=np.arange(0,v.size+1,v.shape[1],dtype=np.int32)
    labels=connected_components(csr_matrix((np.ones(v.size,np.int8),v.ravel(),ptr),
                                           shape=(4096,4096)),directed=False)[1]
    return [np.flatnonzero(labels==i) for i in np.unique(labels)]
def layers(T):
    L=np.full(len(T),-1,int); L[0]=d=0
    front=L==0
    while True:
        front=T[front].any(axis=0)&(L<0)
        if not front.any(): return L,d
        d+=1; L[front]=d
def fuse(P):
    r=len(P); C=Counter(); found=[]
    if any(layers(T)[1]==r-1 for T in P[1:]):
        C["metric"]=1
        return C,found
    C["nonmetric"]=1
    for m in range(1,r-4):
        for I in combinations(range(1,r),m):
            C["unions"]+=1
            T=P[list(I)].sum(axis=0)
            L,d=layers(T)
            if (L<0).any(): C["disconnected"]+=1; continue
            if d<5: C["short"]+=1; continue
            M=np.stack([T[:,L==j].sum(axis=1) for j in range(d+1)],axis=1)
            B=[M[L==j][0] for j in range(d+1)]
            if any(not (M[L==j]==B[j]).all() for j in range(d+1)):
                C["nonDR"]+=1; continue
            b=tuple(int(B[j][j+1]) for j in range(d))
            c=tuple(int(B[j][j-1]) for j in range(1,d+1))
            C["DR"]+=1
            if len(I)>1: C["DR_merged"]+=1
            found.append(((b,c),I))
    return C,found

seenP={}
total=Counter()
answers=defaultdict(list)
done=[]
for name,gg in groups:
    if monotonic()-start>225: break
    O=orbits([linear(t) for t in gg])
    cyc=list({basis(B) for B in O})
    # Any invariant subspace is a sum of spans of vector orbits.
    lattice={()}
    for V in cyc:
        lattice |= {basis(U+V) for U in lattice}
    lat=sorted(lattice,key=lambda U:(len(U),U))
    C=Counter(); rankhist=Counter()
    for W in lat:
        norm=np.arange(4096,dtype=np.int32)
        for t in W: norm=np.minimum(norm,norm^t)
        cosets={}
        for B in O:
            v=np.unique(norm[B]); cosets[int(v[0])]=v
        for U in lat:
            if len(U)-len(W)<5 or any(red(w,U) for w in W): continue
            # Order <32 is treated by the order-64 universal sieve already;
            # it is not otherwise excluded from the hypothesis.
            S=[v for j,v in sorted(cosets.items()) if red(j,U)==0]
            r=len(S)
            rankhist[r]+=1
            if not 6<=r<=12: continue
            R=[int(v[0]) for v in S]
            assert R[0]==0 and sum(map(len,S))==1<<(len(U)-len(W))
            labels=np.full(4096,-1,np.int32)
            for i,V in enumerate(S): labels[V]=i
            P=np.empty((r,r,r),np.int16)
            for i,V in enumerate(S):
                for j,t in enumerate(R):
                    P[i,j,:]=np.bincount(labels[V^t],minlength=r)
            key=P.tobytes()
            if key not in seenP: seenP[key]=fuse(P)
            cc,found=seenP[key]
            C.update(cc)
            for arr,I in found:
                answers[arr].append((name,len(U),len(W),r,U,W,tuple(R[i] for i in I)))
    total.update(C); done.append(name)
    print(name,"order",PG(gg).order(),"cocode orbits",len(O),"invariant subspaces",
          len(lat),"eligible-rank subquotients",sum(rankhist[r] for r in range(6,13)),
          "screen",dict(C),"distinct surviving arrays to date",len(answers),flush=True)

def certificate(b,c):
    x=sp.Symbol("x"); d,k=len(b),b[0]
    b,c=b+(0,),(0,)+c
    one=sp.Poly(1,x,domain=sp.QQ)
    lin=lambda v:sp.Poly(x-v,x,domain=sp.QQ)
    u=[one,lin(0).mul_ground(sp.Rational(1,k))]
    prev,chi=one,lin(0)
    for j in range(1,d+1):
        p=lin(k-b[j]-c[j])
        prev,chi=chi,p*chi-b[j-1]*c[j]*prev
        if j<d: u.append((p*u[-1]-c[j]*u[-2]).mul_ground(sp.Rational(1,b[j])))
    iso=chi.intervals(eps=sp.Rational(1,10**11))
    assert len(iso)==d+1 and all(m==1 for _,m in iso)
    lo,hi=iso[-2][0]
    f,=[v for v,_ in chi.factor_list()[1]
        if (v.eval(lo)==0 if lo==hi else v.count_roots(lo,hi))]
    def delta(i,j):
        p=(i*i*(one-u[j])-j*j*(one-u[i])).rem(f)
        if p.degree()<=0 or lo==hi: return p.eval(lo)
        l,h=lo,hi
        while True:
            a=b=0
            for z in p.all_coeffs():
                v=a*l,a*h,b*l,b*h
                a,b=min(v)+z,max(v)+z
            if a>0 or b<0: return (p.as_expr(),int(sp.sign(a)))
            l,h=f.refine_root(l,h,eps=(h-l)/8)
    return f.as_expr(),(lo,hi),[(i,delta(i,d-1),delta(i,d)) for i in range(d//2+1,d-1)],delta(d-1,d)

print("Complete groups:",done,"aggregate",dict(total),
      "distinct labeled intersection tensors",len(seenP))
for (b,c),ids in sorted(answers.items()):
    print("array",b,c,"number",len(ids),
          "source (H,dim U,dim W,rank,U basis,W basis,adjacent H-orbit reps mod W)",
          max(ids,key=lambda v:len(v[-1])),"certificate",certificate(b,c))
```
