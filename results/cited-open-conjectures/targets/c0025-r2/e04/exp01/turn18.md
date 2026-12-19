```python
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations
from math import lcm
from random import Random
from time import monotonic
import base64, zlib
import numpy as np

# Extend the cyclic-class experiment to the sporadic Suzuki group.
# Construct its rank-three action through the J2 < G2(4) < Suz graph tower.
rng = Random(21894)
clock = monotonic()
def elapsed():
    return round(monotonic()-clock, 1)
def pack(p):
    return base64.b85encode(zlib.compress(p.astype("<u2").tobytes(),9)).decode()
def inv(p):
    q=np.empty_like(p)
    q[p]=np.arange(len(p),dtype=p.dtype)
    return q
def order(p):
    seen=bytearray(len(p))
    d=1
    for i in range(len(p)):
        if not seen[i]:
            a=i
            j=0
            while not seen[a]:
                seen[a]=1
                a=int(p[a])
                j+=1
            d=lcm(d,j)
    return d
def power(p,e):
    y=np.arange(len(p),dtype=np.int16)
    while e:
        if e%2:
            y=p[y]
        p=p[p]
        e//=2
    return y
def bits(w):
    while w:
        b=w&-w
        yield b.bit_length()-1
        w^=b
def mask(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
def setmask(v,n):
    b=np.zeros(n,dtype=bool)
    b[v]=True
    return mask(b)
def randperms(gs):
    a=(gs+[inv(g) for g in gs])*3
    def step():
        i,j=rng.sample(range(len(a)),2)
        a[j]=a[j][a[i] if rng.randrange(2) else inv(a[i])]
        return a[j]
    for _ in range(150):
        step()
    return step
def orbitperm(gs,a):
    T={a:np.arange(len(gs[0]),dtype=np.int16)}
    q=deque([a])
    while q:
        i=q.popleft()
        for g in gs:
            j=int(g[i])
            if j not in T:
                T[j]=g[T[i]]
                q.append(j)
    return T
def involution_action(gs,target):
    # A long-root subgroup in G2(4) has three involutions with the
    # same centralizer. Identify it by the commuting involutions.
    step=randperms(gs)
    igs=[inv(g) for g in gs]
    for trial in range(150):
        p=step()
        d=order(p)
        if d%2:
            continue
        t=power(p,d//2)
        conj=[t]
        ix={t.tobytes():0}
        for u in conj:
            for g,gi in zip(gs,igs):
                y=g[u[gi]]
                k=y.tobytes()
                if k not in ix:
                    ix[k]=len(conj)
                    conj.append(y)
            if len(conj)>3*target:
                break
        if len(conj) not in (target,3*target):
            continue
        act=[np.array([ix[g[u[gi]].tobytes()] for u in conj],dtype=np.int16)
             for g,gi in zip(gs,igs)]
        if len(conj)==target:
            print("Involution orbit",target,"trial",trial,flush=True)
            return act
        commuting=tuple(i for i,u in enumerate(conj) if np.array_equal(u[t],t[u]))
        sets=[np.array(commuting,dtype=np.int16)]
        keys={sets[0].tobytes():0}
        for u in sets:
            for g in act:
                y=np.sort(g[u])
                k=y.tobytes()
                if k not in keys:
                    keys[k]=len(sets)
                    sets.append(y)
            if len(sets)>target:
                break
        if len(sets)==target:
            print("Root subgroups from",len(conj),"involutions; commuting-set orbit",target,flush=True)
            return [np.array([keys[np.sort(g[u]).tobytes()] for u in sets],dtype=np.int16)
                    for g in act]
    raise ArithmeticError(("could not construct conjugation orbit",target))

def orbitals(gs,b,targets):
    # Schreier generators for the point stabilizer, used only to join
    # its orbits. All generators are processed, not just random samples.
    n=len(gs[0])
    T=orbitperm(gs,b)
    Ti={j:inv(t) for j,t in T.items()}
    lab=np.arange(n,dtype=np.int16)
    for i,t in T.items():
        for g in gs:
            h=Ti[int(g[i])][g[t]]
            v=lab[h]
            diff=lab!=v
            if np.any(diff):
                for a,c in zip(lab[diff].copy(),v[diff]):
                    u,w=lab[int(a)],lab[int(c)]
                    if u!=w:
                        lab[lab==max(u,w)]=min(u,w)
    ans={}
    for title,domain,deg,symmetric in targets:
        groups=[np.array([a for a in domain if lab[a]==i],dtype=np.int16)
                for i in sorted(set(int(lab[a]) for a in domain if a!=b))]
        groups=[a for a in groups if b not in a and len(a)<=deg]
        candidates=[(0,())]
        for j,a in enumerate(groups):
            candidates += [(s+len(a),js+(j,)) for s,js in candidates if s+len(a)<=deg]
        good=[]
        for s,js in candidates:
            if s!=deg:
                continue
            a=np.concatenate([groups[j] for j in js])
            if symmetric:
                aset=set(map(int,a))
                if any((i in aset)!=(b in t[a]) for i,t in T.items()):
                    continue
            good.append({i:setmask(t[a],n) for i,t in T.items()})
        print(title,"subdegrees",[len(a) for a in groups],"relations",len(good),flush=True)
        ans[title]=good
    return ans
def isomorphism(A,cells):
    n=len(A)
    while True:
        old=len(cells)
        for X,Y in sorted(cells,key=lambda t:t[0].bit_count()):
            nxt=[]
            for V,W in cells:
                if V.bit_count()==1:
                    if (A[V.bit_length()-1]&X).bit_count()!=(A[W.bit_length()-1]&Y).bit_count():
                        return None
                    nxt.append((V,W))
                else:
                    l,r={},{}
                    for a in bits(V):
                        k=(A[a]&X).bit_count()
                        l[k]=l.get(k,0)|(1<<a)
                    for a in bits(W):
                        k=(A[a]&Y).bit_count()
                        r[k]=r.get(k,0)|(1<<a)
                    if l.keys()!=r.keys() or any(v.bit_count()!=r[k].bit_count() for k,v in l.items()):
                        return None
                    nxt.extend((v,r[k]) for k,v in l.items())
            cells=nxt
            if len(cells)==n:
                p=np.empty(n,dtype=np.int16)
                for v,w in cells:
                    p[v.bit_length()-1]=w.bit_length()-1
                if all(setmask(p[list(bits(a))],n)==A[p[i]] for i,a in enumerate(A)):
                    return p
                return None
        if len(cells)==old:
            break
    _,j=min((v.bit_count(),j) for j,(v,w) in enumerate(cells) if v.bit_count()>1)
    v,w=cells[j]
    b=v&-v
    for a in bits(w):
        c=1<<a
        y=isomorphism(A,cells[:j]+[(b,c),(v^b,w^c)]+cells[j+1:])
        if y is not None:
            return y
    return None

def tower(gs,Y,k,lam,mu):
    m=len(gs[0])
    n=m+Y+1
    ys=involution_action(gs,Y)
    gg=[np.r_[0,1+p,1+m+q].astype(np.int16) for p,q in zip(gs,ys)]
    X=list(range(1,1+m))
    Z=list(range(1+m,n))
    ox=orbitals(gg,1,[("XX",X,lam,True),("XY",Z,k-1-lam,False)])
    oy=orbitals(gg,1+m,[("YY",Z,k-mu,True)])
    for xx in ox["XX"]:
        for xy in ox["XY"]:
            for yy in oy["YY"]:
                A=[0]*n
                A[0]=setmask(X,n)
                for i in X:
                    A[i]=1|xx[i]|xy[i]
                    for j in bits(xy[i]):
                        A[j]|=1<<i
                for j in Z:
                    A[j]|=yy[j]
                assert all(a.bit_count()==k for a in A)
                # The verified group has orbits {0}, X, Z. It suffices
                # to check the common-neighbor identity at one in each.
                if any((A[i]&A[j]).bit_count()!=(lam if A[i]>>j&1 else mu)
                       for i in (0,1,m+1) for j in range(n) if i!=j):
                    continue
                full=(1<<n)-1
                s=isomorphism(A,[(1,2),(full^1,full^2)])
                if s is None:
                    continue
                si=inv(s)
                out=gg+[s[g[si]] for g in gg]
                if len(orbitperm(out,0))==n:
                    print("Rank-three graph",(n,k,lam,mu),"elapsed",elapsed(),flush=True)
                    return out,A
    raise ArithmeticError(("no transitive graph",n))

jhex=[
'000218220e0624081f0c1e0a231a1d030d171b11121c15130119101416040b0720210f090529282c2a2d26272b2561604c4d38393e3f50516263373634353c3d4e4f4445464742432f2e414059584b4a3b3a57565f5e5a5b3130535255545c5d48493233',
'0010160420120508230c0b241102210e1c09061f1b150d1318221a1e01191417030f1d070a2a2b2d27262c2925285b5a5e5f535244455859555460614a4b5051383933324948313035344d4c3d3c2f2e636242434140373657564e4f3a3b47465c5d3f3e',
'00090c0a0b0d100e0f04010203080506072118221c23131d1f241116171b1a20121e141915252a2c2d272b29282630312e2f4445484947465d5c61605e5f4b4a4f4e4c4d51505554525332333637343556575a5b595839383d3c3b3a3e3f424341406362',
'001b141713050607081c221d16100f0e0d1e120402150c0318192101090b111f201a0a232425445d4a323f5751382f2e313029333646345b2d395f3c3b4f3e2a4d424149265c35605e4328565a40593d502c545852614b2b534e4c374527483a47556263',
'30015f5a60192858325203381a3f152b0434272f11624d12483b2e6351211e1f4e26410246571d1756085d3a205b0c374a24294b14332513431b0f053c610d3e3d49160b5c5031184722003545422c2a4c595309072d0636541c0a555e4f442310400e39']
jg=[np.frombuffer(bytes.fromhex(t),dtype=np.uint8).astype(np.int16) for t in jhex]
gg,graph=tower(jg,315,100,36,20)
sg,graph=tower(gg,1365,416,100,96)
N=448345497600
assert N==1782*416*604800

# Deterministic reconstruction of this graph labels the point stabilizer
# with the preceding 416 points as the neighbors of zero. Save two
# certified generating permutations, not a huge character-table file.
def certified_chain(gs,N):
    n=len(gs[0])
    step=randperms(gs)
    I=np.arange(n,dtype=np.int16)
    def stage(u,g):
        t=orbitperm(g,u)
        return [u,g,{i:(a,inv(a)) for i,a in t.items()}]
    S=[stage(0,list(gs))]
    for _ in range(500):
        p=step()
        for u,gens,T in S:
            k=int(p[u])
            if k not in T:
                gens.append(p)
                T.update(stage(u,gens)[2])
                break
            if k!=u:
                p=T[k][1][p]
        else:
            if np.array_equal(p,I):
                continue
            u=int(np.flatnonzero(p!=I)[0])
            S.append(stage(u,[p]))
        s=1
        for _,_,T in S:
            s*=len(T)
        assert s<=N
        if s==N:
            return S
    return None
step=randperms(sg)
for trial in range(8):
    small=[step(),step()]
    S=certified_chain(small,N)
    if S:
        break
else:
    raise ArithmeticError("no certified two-generator model")
print("Suz degree 1782 exact stabilizer factors",[(u,len(T)) for u,_,T in S],flush=True)

# Get exact masses for the largest cyclic classes now. A class with
# centralizer C is counted only if all images of its generators were
# tested, using the exact transversal chain above, not sample frequencies.
I=np.arange(1782,dtype=np.int16)
adj=np.array([[bool(a>>j&1) for j in range(1782)] for a in graph],dtype=bool)
chain=[(u,T) for u,_,T in S if len(T)>1]
def cycles(p):
    seen=bytearray(len(p))
    out=[]
    for i in range(len(p)):
        if not seen[i]:
            c=[]
            while not seen[i]:
                seen[i]=1
                c.append(i)
                i=int(p[i])
            out.append(c)
    return out
def signature(cs):
    return tuple(sorted((len(c),int(adj[c[0],c].sum())) for c in cs))
def measure(p,d):
    a=np.empty((d,len(I)),dtype=np.int16)
    a[0]=I
    for j in range(1,d):
        a[j]=p[a[j-1]]
    cs=cycles(p)
    flat=np.concatenate(cs)
    ll=np.array(list(map(len,cs)))
    offsets=np.cumsum(np.r_[0,ll[:-1]])
    quotient=np.add.reduceat(adj[np.ix_(flat[offsets],flat)],offsets,axis=1,dtype=np.int16)
    col=ll
    for _ in range(3):
        data=np.column_stack([col,quotient.diagonal(),np.sort(128*col[None,:]+quotient,axis=1)])
        old=len(set(col))
        _,col=np.unique(data,axis=0,return_inverse=True)
        if len(set(col))==old:
            break
    lab=np.empty(len(I),dtype=np.int32)
    lab[flat]=np.repeat(col,ll)
    bases=[]
    for u,T in chain:
        pts=np.array(list(T),dtype=np.intp)
        prev=set(map(int,a[:,bases].ravel())) if bases else set()
        k=next((v for v in sorted(prev) if v in T),None)
        if k is None:
            counts=np.bincount(lab[pts])
            k=int(pts[np.argmin(counts[lab[pts]])])
        if k!=u:
            t,ti=T[k]
            a=ti[a[:,t]]
            lab=lab[t]
        bases.append(u)
    p=a[1]
    units=[i for i in range(1,d) if np.gcd(i,d)==1]
    def solver(e):
        yp=a[np.arange(d)*e%d]
        stages=[]
        prev=[]
        for u,T in chain:
            o=a[:,u]
            l=next((j for j in range(1,d) if o[j]==u),d)
            hit=next(((b,list(v).index(u)) for b,v in prev if u in v),None)
            z=np.flatnonzero(lab==lab[u])
            z=z[(adj[z[None,:],yp[:l,z]]==adj[u,o[:l]][:,None]).all(axis=0)]
            stages.append((u,T,hit,z,[(b,len(v),adj[u,v]) for b,v in prev]))
            if hit is None:
                prev.append((u,o[:l]))
        def rec(j,t,ti):
            if j==len(stages):
                return np.array_equal(t[p],yp[1,t])
            u,T,hit,z,rels=stages[j]
            if hit is not None:
                b,k=hit
                ks=[int(ti[yp[k,t[b]]])]
            else:
                for b,l,prof in rels:
                    z=z[(adj[np.ix_(z,yp[:l,t[b]])]==prof).all(axis=1)]
                ks=ti[z]
            for k in ks:
                if int(k) in T:
                    h,hi=T[int(k)]
                    if rec(j+1,t[h],hi[ti]):
                        return True
            return False
        return rec,stages
    r,stages=solver(1)
    c=1
    for j,(u,T,hit,z,rels) in enumerate(stages):
        if hit is None:
            for b,l,prof in rels:
                z=z[(adj[np.ix_(z,a[:l,b])]==prof).all(axis=1)]
            c*=1+sum(r(j+1,*T[int(k)]) for k in z if k!=u and int(k) in T)
    aut=1+sum(solver(e)[0](0,I,I) for e in units[1:])
    assert N%(c*aut)==0 and len(units)%aut==0
    return d,c,c*aut,len(units)//aut,int(np.sum(p==I))
buckets={}
seen=Counter()
for _ in range(2200):
    p=step()
    cs=cycles(p)
    sh=tuple(sorted(map(len,cs)))
    seen[sh]+=1
    if seen[sh]<=5:
        buckets.setdefault(signature(cs),p.copy())
print("Suz candidate signatures by order",sorted(Counter(lcm(*(k for k,_ in sig)) for sig in buckets).items()),flush=True)
rows=[]
for sig,p in sorted(buckets.items(),key=lambda z:-lcm(*(k for k,c in z[0]))):
    d=lcm(*(k for k,c in sig))
    if d<7 or elapsed()>245:
        break
    row=measure(p,d)
    rows.append(row)
    print("Suz rational row (d,C,Ncyc,split,fix1782)",row,flush=True)
print("Suz partial mass",sum(Fraction(s,c) for d,c,no,s,f in rows),flush=True)
def report(label,miss):
    D=sum(N//c*s for d,c,no,s,f in rows if miss(d,f))
    print(label,"D >=",D,"delta >=",Fraction(D,N),"margin >=",325*D-89*N,
          "EXCLUDED" if 325*D>=89*N else "UNRESOLVED",flush=True)
report("Suz/G2(4)",lambda d,f:not f)
for label,h in [("U5(2)",13685760),("3.U4(3).2",3*3265920*2),
                ("2^(1+6).U4(2)",128*25920),("M12:2",190080),("J2:2",1209600),
                ("3^5:M11",243*7920),("2^(4+6):3.A6",1024*1080),
                ("A7",2520),("L3(3):2",11232)]:
    if N%h==0:
        report("Suz / "+label,lambda d,f:h%d!=0)
print("Suz generators packed as zlib-compressed little-endian uint16, base85:")
for p in small:
    print(pack(p),flush=True)
```
