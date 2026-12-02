```python
from collections import Counter, defaultdict
from functools import lru_cache
from math import gcd, isqrt
from random import Random
import numpy as np
import sympy as sp
from sympy.combinatorics import Permutation, PermutationGroup

# Separate validation of actual coset characters from the diameter filter:
# an actual rank-6 action need not have six irreducible summands.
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

def sieve(name,gg,N):
    assert pg(gg).order()==N
    e=bytes(range(len(gg[0])))
    tab=lambda p:bytes.maketrans(e,p)
    inverse=lambda p:e.translate(bytes.maketrans(p,e))
    tg=[tab(p) for p in gg]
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
                w=pi.translate(T).translate(s); k=idx[w]
                if lab[k]<0: lab[k]=j; Q.append(w)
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
    rng=Random(1701)
    for _ in range(12):
        full=np.tensordot([rng.randrange(100) for _ in rational],CC,axes=(0,0))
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
        row=tuple(sp.Integer(l*d)*v for v in u)
        assert all(v.is_Integer for v in row)
        chars.append((l,d,tuple(map(int,row))))
    chars.sort(key=lambda c:(c[1],c[0],c[2]))
    assert chars[0]==(1,1,(1,)*t) and sum(l*d*d for l,d,_ in chars)==N
    assert all(sum(z*p*q for z,p,q in zip(sz,A,B))==(N*l if i==j else 0)
               for i,(l,d,A) in enumerate(chars) for j,(_,_,B) in enumerate(chars))
    print(name,"ordinary/rational classes",r,t,"validated character orthogonality",flush=True)

    # Every rank-r transitive coset action has a single trivial constituent,
    # rank = sum m_chi^2, and equal multiplicities on Galois conjugates.
    # A nonmetric source has d <= r-2; independently d+1 cannot exceed
    # the number of irreducible summands counted with multiplicity.
    degmax=(1+isqrt(1+44*N))//2
    orders=[len(a) for a in powers]
    cycles=[[(b,tags[a[b%len(a)]]) for b in sp.divisors(len(a))] for a in powers]
    divisors={n for n in range(6,degmax+1) if N%n==0}
    rawpairs=set(); eligible=defaultdict(set); C=Counter()
    divclasses={int(v):[j for j,k in enumerate(orders) if v%k==0]
                for v in sp.divisors(N)}
    @lru_cache(None)
    def orbit_possible(n,rank):
        H=N//n
        ds=[int(v) for v in sp.divisors(H) if v<n]
        bit=1; mask=(1<<n)-1
        for _ in range(rank-1):
            nxt=0
            for v in ds: nxt|=bit<<v
            bit=nxt&mask
        return bool(bit>>(n-1))
    def test(pi,rank,dims):
        n=pi[0]
        if rank<6 or n not in divisors or n-1>(rank-1)*(N//n): return
        if any(v<0 or v>=n for v in pi[1:]): return
        inv=[divmod(sizes[i]*pi[tags[i]],n) for i in range(r)]
        if any(rem for _,rem in inv): return
        H=N//n
        inventory=[a for a,_ in inv]
        assert sum(inventory)==H
        for seq in cycles:
            have=[]
            for b,j in seq:
                left=pi[j]-sum(length*num for length,num in have if b%length==0)
                if left<0 or left%b: return
                have.append((b,left//b))
        # Necessary tests on the putative stabilizer, not existence claims.
        if any(inventory[j] and H%o for j,o in enumerate(orders)): return
        for v in sp.divisors(H):
            if sum(inventory[j] for j in divclasses[v])%v: return
        for p,a in sp.factorint(H).items():
            if a!=1: continue
            num,rem=divmod(sum(k for k,o in zip(inventory,orders) if o==p),p-1)
            if rem or num%p!=1 or (H//p)%num: return
        if not orbit_possible(n,rank): return
        rawpairs.add((n,rank)); C["character_candidates"]+=1
        dmax=min(11,rank-2,len(dims)-1)
        if dmax<5: return
        C["nonmetric_diameter_eligible"]+=1
        eligible[n].add((rank,dmax,tuple(sorted(dims[1:]))))
    nontriv=sorted(chars[1:],key=lambda c:-c[0]*c[1])
    def visit(i,pi,rank,dims):
        if i==len(nontriv):
            test(pi,rank,dims); return
        l,d,c=nontriv[i]
        for m in range(1+isqrt((12-rank)//l)):
            if pi[0]+m*l*d>degmax: break
            visit(i+1,pi if m==0 else tuple(a+m*b for a,b in zip(pi,c)),
                  rank+l*m*m,dims+(d,)*(l*m))
    visit(0,(1,)*t,1,(1,))
    print(name,"pre-diameter degree/rank superset:",sorted(rawpairs),flush=True)
    if name=="M11":
        expected={(110,7),(132,8),(144,6),(165,8),(220,12)}
        assert expected<=rawpairs,("missing certified actions",expected-rawpairs)
        print("M11 exhaustive coset-action positive controls all present",flush=True)
    print(name,dict(C),"eligible profiles (degree,max rank,max d,min nontrivial irrep degree):",
          [(n,max(a for a,b,c in S),max(b for a,b,c in S),min(min(c) for a,b,c in S))
           for n,S in sorted(eligible.items())],flush=True)

for name,gg,N in [("M11",m11(11),7920),("M12",m12,95040),
                  ("M22",m22,443520),("J2",j2,604800)]:
    sieve(name,gg,N)
```
