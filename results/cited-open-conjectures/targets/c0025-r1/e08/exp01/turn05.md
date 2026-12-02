```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, lcm
from random import Random
import numpy as np

def census():
    # Independently census the stabilizer, including elements fixing ONLY
    # the base vertex. This also decides which orders are missed in full.
    H, G = 251596800, 448345497600
    rng = Random(53881)
    mul = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]], np.uint8)
    basis = (4**np.arange(6)).astype(np.uint16)
    V = ((np.arange(4096)[:,None]//basis)%4).astype(np.uint8)
    scal = np.array([mul[t,V].astype(np.uint16)@basis for t in range(4)])
    canon = np.min(scal[1:],axis=0)
    P = np.unique(canon[1:])
    lookup = np.searchsorted(P,canon)
    A = []
    for t in (1,2):
        Y=V.copy(); Y[:,0]^=mul[t,V[:,1]]; Y[:,4]^=mul[t,V[:,3]]
        A.append(Y.astype(np.uint16)@basis)
        Y=V.copy(); Y[:,0]^=mul[mul[t,t],V[:,3]]
        Y[:,4]^=mul[t,V[:,2]]; Y[:,5]^=mul[t,V[:,1]]
        A.append(Y.astype(np.uint16)@basis)
    A.extend(V[:,j].astype(np.uint16)@basis for j in
             ([1,2,0,4,5,3],[3,4,5,0,1,2]))
    A=np.array(A)
    def ev(gs,w):
        p=np.arange(len(gs[0]),dtype=np.uint16)
        for i in w: p=gs[i][p]
        return p
    def setorb(seed,gens,cap):
        rows=[np.sort(np.array(seed,dtype=np.int16))]
        pos={rows[0].tobytes():0}; maps=[]
        for row in rows:
            m=[]
            for g in gens:
                v=np.sort(g[row]).astype(np.int16); k=v.tobytes()
                if k not in pos:
                    assert len(rows)<cap
                    pos[k]=len(rows); rows.append(v)
                m.append(pos[k])
            maps.append(m)
        assert len(rows)==cap
        return np.array(maps,np.uint16).T.copy()
    B=setorb(lookup[[1,256,257,513,769]],lookup[A[:,P]],1365)
    w=tuple(map(int,"232542442145324442152350503111401130450422520"))
    v=tuple(map(int,"143541540401211303322133344533041400204351351"))
    J=[ev(B,w),ev(B,v)]
    left=set(range(1365)); sets=[]
    while left:
        x=min(left); left.remove(x); s=[x]
        for x in s:
            for p in J:
                y=int(p[x])
                if y in left: left.remove(y); s.append(y)
        sets.append(s)
    S,=[s for s in sets if len(s)==315]
    C=setorb(S,B,416)
    Z=np.concatenate([C,B+416],axis=1)
    I=np.arange(1781,dtype=np.uint16)
    U=np.arange(4096,dtype=np.uint16)
    def inv(p):
        r=np.empty_like(p); r[p]=U
        return r
    def trans(gens,x):
        pos=np.full(4096,-1,dtype=int); pos[x]=0
        pts=[x]; rows=[U]
        for i,u in enumerate(pts):
            for p in gens:
                z=int(p[u])
                if pos[z]<0:
                    pos[z]=len(rows); pts.append(z); rows.append(p[rows[i]])
        return pos,np.array(rows)
    def chain():
        order=H; gens=list(A); factors=[]
        while order>1:
            moved=np.flatnonzero(gens[0]!=U)
            x=1 if not factors else int(rng.choice(moved))
            pos,rows=trans(gens,x); n=len(rows)
            assert order%n==0
            ri=np.array([inv(r) for r in rows])
            factors.append((rows,ri))
            order//=n
            if order==1: return factors
            new=[]
            for _ in range(48):
                r=rows[rng.randrange(n)]; s=rng.choice(gens)
                p=ri[pos[s[r[x]]]][s[r]]
                if np.any(p!=U): new.append(p)
            if not new: return None
            gens=new
    for _ in range(30):
        factors=chain()
        if factors: break
    assert factors and len(factors[0][0])==4095
    print("H stabilizer chain", [len(u) for u,ui in factors],flush=True)

    def mat(m,n):
        out=0
        for i in range(6):
            out=out ^ scal[(n>>(2*i))&3,m[...,i,None]]
        return out
    # H = {a*b : a transversal at a vector, b in its stabilizer},
    # uniquely. a^-1*y*a = b*x*b^-1 iff (a*b)*x = y*(a*b).
    # All matrices are stored exactly as the six images of basis vectors.
    a,ai=(r[:,basis] for r in factors[0])
    b=bi=basis[None,:]
    for rr,ri in reversed(factors[1:]):
        b0,bi0=b,bi
        b=np.concatenate([r[b0] for r in rr])
        bi=np.concatenate([mat(bi0,r[basis]) for r in ri])
    assert len(b)*len(a)==H
    assert np.all(mat(a,ai)==basis) and np.all(mat(b,bi)==basis)
    def hist(m):
        return np.unique(np.ascontiguousarray(m).view("V12").ravel(),
                         return_counts=True)
    def dot(l,r):
        lk,lc=l; rk,rc=r
        p=np.searchsorted(rk,lk)
        valid=p<len(rk); p=p[valid]; ok=rk[p]==lk[valid]
        return int(lc[valid][ok] @ rc[p[ok]])
    def order(p):
        seen=bytearray(len(p)); n=1
        for i in range(len(p)):
            if seen[i]: continue
            j=i; d=0
            while not seen[j]:
                seen[j]=1; d+=1; j=int(p[j])
            n=lcm(n,d)
        return n
    def trace(x):
        return int(np.bitwise_xor.reduce((x>>(2*np.arange(6)))&3))

    buckets=defaultdict(list); attempts=Counter(); inventory=[]
    covered=0
    for trial in range(3500):
        word=[rng.randrange(6) for _ in range(32)]
        linear=ev(A,word); perm=ev(Z,word)
        n=order(perm)
        cols=[basis]
        for j in range(1,n): cols.append(linear[cols[-1]])
        assert np.array_equal(linear[cols[-1]],basis)
        p=I
        for j in range(n):
            x=cols[j]; o=n//gcd(n,j)
            f1=int(np.count_nonzero(p[:416]==I[:416]))
            f2=int(np.count_nonzero(p[416:]==I[416:]))
            key=(o,f1,f2,trace(x),trace(cols[-j%n]))
            p=perm[p]
            if attempts[key]>=8+trial//250: continue
            attempts[key]+=1
            lhs=hist(mat(ai,mat(x,a)))
            if any(dot(lhs,r) for r in buckets[key]): continue
            rhs=hist(mat(b,mat(x,bi)))
            cent=dot(lhs,rhs)
            assert cent>0 and H%cent==0
            buckets[key].append(rhs)
            inventory.append((o,1+f1+f2,cent))
            covered+=H//cent
            assert covered<=H
        if covered==H: break
    print("H class count, covered order, sampled words:",
          len(inventory),covered,trial+1,flush=True)
    assert covered==H, "incomplete stabilizer census"
    print("all orders represented in H:",sorted(set(o for o,f,c in inventory)))
    cover=defaultdict(Fraction)
    for o,f,c in inventory: cover[o]+=Fraction(1,c*f)
    delta=1-sum(cover.values())
    print("independent stabilizer-class D and delta:",G*delta,delta)
    # Label zero classes by the two adjacency character values.  The
    # trace of adjacency*g is 416+20*chi780-16*chi1001, and on a
    # zero class chi1001=-1-chi780.
    zero=[(3,324,34992,1),(4,432,288,1),(6,324,432,1),(6,540,1296,2),
          (8,432,32,1),(9,432,54,2),(11,396,11,1),(12,432,36,1),
          (12,396,24,1),(12,468,72,1),(14,396,28,1),(18,432,18,2),
          (20,360,20,1),(24,468,24,1)]
    D=0
    for o,tr,c,k in zero:
        assert (tr-432)%36==0 and G%c==0
        e=(tr-432)//36; D+=k*(G//c)
        print("(order,chi780,chi1001,classes,size_each,whole_order_missed)",
              (o,e,-1-e,k,G//c,o not in cover))
    assert D==G*delta
    print("D11, Dother, D, margin:",G//11,D-G//11,D,325*D-89*G)
census()
```
