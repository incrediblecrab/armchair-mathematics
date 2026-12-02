```python
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
import numpy as np
import sympy as sp
from sympy.combinatorics import Permutation, PermutationGroup

# Search intermediate fusion schemes, not just orbital schemes themselves.
# The Golay graphs are positive controls: this search must detect an actual
# d-1 winner even when its adjacency splits into several fine orbitals.
start = monotonic()
def perm(*cycles):
    p = list(range(24))
    for c in cycles:
        for i,j in zip(c,c[1:]+c[:1]): p[i-1] = j-1
    return Permutation(p)
g = perm(list(range(1,24)))
h = perm([3,17,10,7,9],[4,13,14,19,5],[8,18,11,12,23],[15,20,22,21,16])
M22 = PermutationGroup([g,h]).stabilizer(22)
M21 = M22.stabilizer(21)
assert M22.order()==443520 and M21.order()==20160

def basis(vs):
    B = {}
    for z in vs:
        v = int(z)
        while v:
            i = v.bit_length()-1
            if i not in B:
                B[i] = v
                break
            v ^= B[i]
    return tuple(B[i] for i in sorted(B,reverse=True))
def red(v,B):
    for w in B: v = min(v,v^w)
    return v
G = basis([(0xc75<<j)|(1<<23) for j in range(12)])
assert len(G)==12
pos = [i for i in range(24) if i not in {v.bit_length()-1 for v in G}]
def coord(v):
    z = red(v,G)
    return sum(((z>>j)&1)<<i for i,j in enumerate(pos))
cols = [coord(1<<j) for j in range(24)]
def maps(H):
    pp = []
    for p in H.generators:
        T = np.zeros(4096,np.int32)
        for i,j in enumerate(pos):
            T[1<<i:2<<i] = T[:1<<i]^cols[p(j)]
        assert all(T[cols[i]]==cols[p(i)] for i in range(24))
        pp.append(T)
    return pp
def bits(a):
    while a:
        v = a & -a
        yield v.bit_length()-1
        a -= v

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
    iso=chi.intervals(eps=sp.Rational(1,10**10))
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

arrays = defaultdict(list)
def experiment(name,H,direction):
    pp=maps(H)
    assert all(p[direction]==direction for p in pp)
    def norm(a): return np.minimum(a,a^direction)
    # Canonical quotient representatives have the leading pivot of direction
    # zero, so their bitwise XOR is still canonical.
    V=sorted(set(norm(np.arange(4096)).tolist()))
    axes=basis(V)
    chars=[t for t in V if t]
    assert len(V)==1<<len(axes)
    unseen=set(V); O=[]
    while unseen:
        x=min(unseen); unseen.remove(x); Q=[x]
        for y in Q:
            for p in pp:
                z=int(norm(p[y]))
                if z in unseen: unseen.remove(z); Q.append(z)
        O.append(np.array(sorted(Q),np.int32))
    r=len(O); allrel=(1<<r)-1; reps=[int(v[0]) for v in O]
    labels=np.full(4096,-1,np.int32)
    for i,Y in enumerate(O): labels[Y]=i
    P=np.empty((r,r,r),np.int32)
    for a,Y in enumerate(O):
        for i,z in enumerate(reps):
            P[a,i]=np.bincount(labels[z^Y],minlength=r)
    supp=[[sum(1<<int(j) for j in np.flatnonzero(row)) for row in T] for T in P]
    def layers(cols):
        L=[1]; visited=1
        while visited!=allrel:
            nxt=0
            for i in bits(L[-1]): nxt|=cols[i]
            nxt &= ~visited
            if not nxt: break
            L.append(nxt); visited|=nxt
        return tuple(L),visited
    def neighbors(I):
        v=[0]*r
        for a in I:
            v=[x|y for x,y in zip(v,supp[a])]
        return v

    # Given an actual DR union, enumerate ALL association schemes between
    # its distance partition and the fine orbital partition, through rank 12.
    # Split a cell, then force the coarsest refinement with constant
    # intersection numbers. Every possible target refining that split must
    # also refine this closure. All relations here are self-transpose.
    def fusion_search(L):
        root=tuple(sorted(tuple(bits(a)) for a in L))
        if len(root)>12: return {},None
        @lru_cache(None)
        def close(B):
            if len(B)>12: return None
            Z=np.zeros((len(B),r),np.int32)
            for i,A in enumerate(B): Z[i,list(A)]=1
            T=np.einsum("ah,hij,bj->iab",Z,P,Z,optimize=True)
            out=[]
            for A in B:
                groups=defaultdict(list)
                for i in A: groups[T[i].tobytes()].append(i)
                out.extend(tuple(v) for v in groups.values())
            C=tuple(sorted(out))
            return B if C==B else close(C)
        assert close(root)==root
        found={root}; queue=[root]
        hist=Counter(); witness=None
        for B in queue:
            metric=False
            for A in B:
                if A==(0,): continue
                W,visited=layers(neighbors(A))
                if visited==allrel and len(W)==len(B):
                    metric=True; break
            hist[len(B),"metric" if metric else "nonmetric"]+=1
            if not metric and 6<=len(B)<=12 and witness is None:
                witness=B
            if len(B)==12: continue
            for j,A in enumerate(B):
                for m in range(1,1<<(len(A)-1)):
                    U=tuple(A[i+1] for i in bits(m))
                    J=tuple(i for i in A if i not in U)
                    C=close(tuple(sorted(B[:j]+B[j+1:]+(U,J))))
                    if C is not None and C not in found:
                        found.add(C); queue.append(C)
        return dict(hist),witness

    # Prune supersets only when diameter is already <=4, or when even all
    # remaining steps lie in a proper linear subspace. Character annihilators
    # implement the latter test exactly, including on the quotient.
    J=sorted(range(1,r),key=lambda j:-len(O[j]))
    kill=[]
    for j in J:
        B=basis(O[j])
        kill.append(sum(1<<t for t in chars if all((t&v).bit_count()%2==0 for v in B)))
    allchar=sum(1<<t for t in chars)
    suffix=[allchar]*(len(J)+1)
    for j in reversed(range(len(J))): suffix[j]=suffix[j+1]&kill[j]
    assert suffix[0]==0
    C=Counter(); survivors=[]
    def visit(j,I,T,ann):
        C["nodes"]+=1
        if ann&suffix[j]:
            C["disconnected_completions"]+=1
            return
        if not ann:
            L,visited=layers(T)
            assert visited==allrel
            d=len(L)-1
            if d<5:
                C["short_supersets"]+=1
                return
            # Evaluate a union only once, when no more atoms are to be added.
            if j==len(J):
                C["connected_long"]+=1
                M=P[list(I)].sum(axis=0)
                shells=[list(bits(A)) for A in L]
                V=np.stack([M[:,A].sum(axis=1) for A in shells],axis=1)
                if any(not (V[A]==V[A[0]]).all() for A in shells):
                    C["nonDR"]+=1; return
                b=tuple(int(V[A[0],i+1]) for i,A in enumerate(shells[:-1]))
                c=tuple(int(V[A[0],i-1]) for i,A in enumerate(shells) if i)
                C["DR"]+=1
                survivors.append((b,c,tuple(sorted(I)),L))
                return
        if j==len(J): return
        visit(j+1,I,T,ann)
        a=J[j]
        visit(j+1,I+(a,),[x|y for x,y in zip(T,supp[a])],ann&kill[j])
    visit(0,(),[0]*r,allchar)
    print("G, quotient direction, degree, orbital rank:",name,direction,len(V),r,
          "complete adjacency-union sieve:",dict(C),flush=True)
    for b,c,I,L in survivors:
        hist,w=fusion_search(L)
        source=(name,direction,tuple(reps[i] for i in I))
        arrays[b,c].append(source)
        print("  degree/valency/diameter",len(V),b[0],len(b),
              "adjacent orbit representatives",source[-1],
              "containing schemes through rank 12",hist,
              "first nonmetric partition (cells given by fine-orbit reps)",
              None if w is None else tuple(tuple(reps[j] for j in A) for A in w),
              flush=True)

for name,H in (("M22",M22),("M21",M21)):
    for direction in (0,cols[22]^cols[23]):
        if monotonic()-start>200:
            print("Time cutoff before",name,direction,flush=True)
            break
        experiment(name,H,direction)
print("Distinct arrays",len(arrays),"binary coordinate basis",pos)
for (b,c),ids in sorted(arrays.items()):
    print("array",b,c,"number of occurrences",len(ids),"first source",ids[0],
          "exact theta1 factor/isolation, same-index D pairs, endpoint D:",certificate(b,c))
```
