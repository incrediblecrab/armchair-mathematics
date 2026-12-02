```python
from collections import Counter, defaultdict
from math import gcd, isqrt
from random import Random
import numpy as np
import sympy as sp
from sympy.combinatorics import Permutation, PermutationGroup

# Bound ALL rank-6..12 coset actions of three more sporadic simple groups,
# not just the previously constructed actions. First enumerate a superset
# of their possible permutation characters, computed from the groups.
def perm(n,*cc):
    p=list(range(n))
    for c in cc:
        for i,j in zip(c,c[1:]+c[:1]): p[i-1]=j-1
    return bytes(p)
def pg(gs): return PermutationGroup([Permutation(list(p)) for p in gs])
def small(stream,target):
    out=[]; H=None
    for p in stream:
        t=Permutation(list(p))
        if t.is_identity or (H is not None and H.contains(t)): continue
        out.append(p); H=pg(out)
        assert target%H.order()==0
        if H.order()==target: return out
    raise AssertionError("incomplete generators")
m11=lambda n:[perm(n,list(range(1,12))),perm(n,[3,7,11,8],[4,10,5,6])]
m12=m11(12)+[perm(12,[1,12],[2,11],[3,6],[4,8],[5,9],[7,10])]
g=perm(23,list(range(1,24)))
h=perm(23,[3,17,10,7,9],[4,13,14,19,5],[8,18,11,12,23],[15,20,22,21,16])
H=pg([g,h]).stabilizer(22)
m22=small((bytes(t.array_form) for t in H.generators),443520)
j2=[bytes.fromhex(v) for v in (
"0002040e011211081a0d0b191c160f03181415100605091d130a071e1f20230c1722241b212d2f252a362b283227393026354b552e41444e56343b483c4750383e31545a2946604f3a494a2c594d613d4053525e575f3f4258635b435c5d51334537624c",
"0013032414051c0c010f150b181a07060d101922210a041b0e121117091d1e02231608201f3d4b325f2d2726472f453733414e363c4a4f29402e513a46615849504257592b605c28623e54445b352a30565e48524d2538313f435a4c345d3b2c39555363",
"000102061d1603070d110a140c080e221009121f0b230517181b24191c042113201e0f151a255b315748524340413f3c422734463235385636393a3e2f553b2e2c2d302b4c5e335329496059445150624e4d2a47583d3728544b5d265f5a455c4a614f63",
"0201043a0039112a34522f3b250d300b353c2b1c1408091d2d0e1238414943182042323e36310310052c2e1a571f0748190c4462152754375a28260f064756405b134b5022464d5c0a1751214c45614f1e53164a2455232959631b3f3d4e5e33605d5f58")]

def character_sieve(name,gg,N):
    assert pg(gg).order()==N
    e=bytes(range(len(gg[0])))
    tab=lambda p:bytes.maketrans(e,p)
    inverse=lambda p:e.translate(bytes.maketrans(p,e))
    tg=[tab(p) for p in gg]
    # Enumerate ordinary conjugacy classes directly. Their total size is
    # independently known, so a missing class or generator cannot pass.
    G=[e]; idx={e:0}
    for v in G:
        for t in tg:
            w=v.translate(t)
            if w not in idx: idx[w]=len(G); G.append(w)
    assert len(G)==N
    cm=[(t,inverse(p)) for t,p in zip(tg,gg)]
    lab=np.full(N,-1,np.int32); reps=[]; sizes=[]
    for i,p in enumerate(G):
        if lab[i]>=0: continue
        j=len(reps); reps.append(p); Q=[p]; lab[i]=j
        for v in Q:
            T=tab(v)
            for s,pi in cm:
                w=pi.translate(T).translate(s)
                h=idx[w]
                if lab[h]<0: lab[h]=j; Q.append(w)
        sizes.append(len(Q))
    r=len(reps)
    assert sum(sizes)==N
    powers=[]
    for p in reps:
        q=e; a=[]; t=tab(p)
        while True:
            a.append(int(lab[idx[q]])); q=q.translate(t)
            if q==e: break
        powers.append(a)
    rational=[]
    for a in powers:
        S=tuple(sorted({a[j] for j in range(len(a)) if gcd(j,len(a))==1}))
        if S not in rational: rational.append(S)
    assert sorted(i for S in rational for i in S)==list(range(r))
    t=len(rational); rr=[S[0] for S in rational]
    tags=[next(j for j,S in enumerate(rational) if i in S) for i in range(r)]
    sz=[sum(sizes[i] for i in S) for S in rational]
    labels=np.array(tags,dtype=int)[lab]
    CC=np.empty((t,r,r),np.int64)
    for j,p in enumerate(reps):
        T=tab(p)
        dest=np.fromiter((idx[y.translate(T)] for y in G),np.int32,count=N)
        CC[:,j,:]=np.bincount(r*labels+lab[dest],minlength=t*r).reshape(t,r)
    del idx,G
    # Rational class sums act by integers on every complex irrep. On the
    # rational-class space their joint characters are the Galois orbits
    # of irreps. On the ordinary class space each repeats by its orbit size.
    rng=Random(1701)
    for _ in range(10):
        weights=[rng.randrange(100) for _ in rational]
        full=np.tensordot(weights,CC,axes=(0,0))
        M=sp.Matrix(np.stack([full[rr][:,list(S)].sum(axis=1) for S in rational],axis=1))
        roots=M.charpoly().as_poly().ground_roots()
        if len(roots)==t: break
    assert len(roots)==t
    multiplicity=sp.Matrix(full).charpoly().as_poly().ground_roots()
    assert sum(multiplicity.values())==r
    chars=[]
    for a in roots:
        V=(M-a*sp.eye(t)).nullspace()
        assert len(V)==1 and V[0][0]!=0
        u=V[0]/V[0][0]
        l=int(multiplicity[a])
        sq=sp.Integer(N)/(l*sum(k*z*z for k,z in zip(sz,u)))
        assert sq.is_Integer and sq>0
        d=isqrt(int(sq)); assert d*d==sq
        # The Galois sum is an integer character of degree l*d and norm l.
        row=tuple(sp.Integer(l*d)*v for v in u)
        assert all(v.is_Integer for v in row)
        chars.append((l,d,tuple(map(int,row))))
    chars.sort(key=lambda c:(c[1],c[0],c[2]))
    assert chars[0]==(1,1,(1,)*t)
    assert sum(l*d*d for l,d,_ in chars)==N
    assert all(sum(z*p*q for z,p,q in zip(sz,A,B))==(N*l if i==j else 0)
               for i,(l,d,A) in enumerate(chars) for j,(_,_,B) in enumerate(chars))
    print(name,"class counts ordinary/rational",r,t,
          "(Galois orbit size, complex irrep degree)",[(l,d) for l,d,_ in chars],flush=True)

    good=Counter(); profiles=defaultdict(set); allpairs=set()
    cycles=[]
    for a in powers:
        m=len(a)
        cycles.append([(b,tags[a[b%m]]) for b in range(1,m+1) if m%b==0])
    def test(pi,rank,nsummands):
        if not 6<=rank<=12 or nsummands<6: return
        n=pi[0]
        if n<6 or N%n or n-1>(rank-1)*(N//n): return
        # A nontrivial transitive action of each of these simple groups
        # is faithful. Fixed-coset counts give |C intersect H|=|C|pi(C)/n.
        if any(v<0 or v>=n for v in pi[1:]): return
        if any(sizes[i]*pi[tags[i]]%n for i in range(r)): return
        # Restrictions to every cyclic subgroup must be actual permutation
        # characters: recover numbers of cycles of each length from pi(g^b).
        for seq in cycles:
            have=[]
            for b,j in seq:
                left=pi[j]-sum(length*num for length,num in have if b%length==0)
                if left<0 or left%b: return
                have.append((b,left//b))
        good["characters"]+=1
        allpairs.add((n,rank))
        # If d+1 equals the orbital rank, the graph's distance scheme IS
        # the source, which is then metric, not a nonmetric source.
        dmax=min(11,rank-2,nsummands-1)
        if dmax>=5: profiles[n].add((rank,dmax))
    def visit(i,pi,rank,nsummands):
        if i==len(chars):
            test(pi,rank,nsummands); return
        l,d,c=chars[i]
        for m in range(1+isqrt((12-rank)//l)):
            visit(i+1,pi if m==0 else tuple(a+m*b for a,b in zip(pi,c)),
                  rank+l*m*m,nsummands+l*m)
    visit(1,(1,)*t,1,1)
    if name=="M11":
        assert {(110,7),(132,8),(144,6),(165,8),(220,12)}<=allpairs
    print(name,"permutation-character candidates",good["characters"],
          "degree, maximal rank, maximal nonmetric diameter (separate upper bounds):",
          [(n,max(a for a,b in S),max(b for a,b in S)) for n,S in sorted(profiles.items())],
          flush=True)
for nm,gg,N in [("M11",m11(11),7920),("M12",m12,95040),
                ("M22",m22,443520),("J2",j2,604800)]:
    character_sieve(nm,gg,N)
```
