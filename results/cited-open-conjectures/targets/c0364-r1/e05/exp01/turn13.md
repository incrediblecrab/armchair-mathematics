```python
import itertools, math, time, hashlib
from collections import Counter
from functools import lru_cache
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=time.monotonic()
V=[(i,j) for i in range(9) for j in range(9-i)]
ix={z:k for k,z in enumerate(V)}
I=[z for z in V if min(*z,8-sum(z))>0]
D=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def nb(z,k):
    a,b=D[k%6]; return z[0]+a,z[1]+b
E=[]; H=[]; ei={}
for p in V:
    for k in range(3):
        q,r,t=(nb(p,j) for j in (k,k-1,k+1))
        if all(z in ix for z in (q,r,t)):
            ei[p,q]=ei[q,p]=len(E); E.append((p,q)); row=np.zeros(45,dtype=np.int64)
            for z,c in ((p,1),(q,1),(r,-1),(t,-1)): row[ix[z]]=c
            H.append(row)
H=np.array(H); A=H[:,[ix[z] for z in I]]
B=np.zeros((42,84),dtype=np.int64)
for j,p in enumerate(I):
    for k in range(6): B[2*j:2*j+2,ei[p,nb(p,k)]]=D[k]
assert not (B@H).any()
sides=[[(i,0) for i in range(9)],[(8-i,i) for i in range(9)],[(0,8-i) for i in range(9)]]
gap=[[tuple(i for i,e in enumerate(E) if z in e) for z in side[1:-1]] for side in sides]
def rat(x):
    for q in (1,2,3,4,6,12,24,60,120):
        z=np.rint(q*x)
        if np.max(abs(q*x-z),initial=0)<1e-7 and np.max(abs(z),initial=0)<10**8:
            return z.astype(np.int64),q
    f=[Fraction(float(a)).limit_denominator(10000) for a in x]
    q=math.lcm(*(a.denominator for a in f))
    return np.array([int(a*q) for a in f],dtype=object),q
@lru_cache(None)
def lr1(a,b,c):
    if any(x>y for x,y in zip(a,c)) or sum(a)+sum(b)!=sum(c): return 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    f={}; used=[0]*len(b)
    def rec(pos):
        if pos==len(cells): return 1
        i,j=cells[pos]; ans=0
        for v in range(f.get((i-1,j),-1)+1,min(i,f.get((i,j+1),i))+1):
            if used[v]==b[v] or (v and used[v]>=used[v-1]): continue
            used[v]+=1; f[i,j]=v
            ans+=rec(pos+1)
            used[v]-=1; del f[i,j]
            if ans>=2: return 2
        return ans
    return rec(0)
horn=[]
for r in range(1,8):
    ss=list(itertools.combinations(range(1,9),r))
    sh=[tuple(x-i-1 for i,x in reversed(list(enumerate(s)))) for s in ss]
    by={}
    for i,a in enumerate(sh): by.setdefault(sum(a),[]).append(i)
    for i,a in enumerate(sh):
        for j,b in enumerate(sh):
            for h in by.get(sum(a)+sum(b),()):
                if lr1(a,b,sh[h])!=1: continue
                bb=np.zeros(45,dtype=np.int64)
                for side,sel in zip(sides,(ss[i],ss[j],tuple(9-z for z in ss[h]))):
                    for z in sel: bb[ix[side[z]]]+=1; bb[ix[side[z-1]]]-=1
                lp=linprog(np.ones(84),A_eq=H.T,b_eq=bb,bounds=(0,None),method='highs')
                assert lp.success
                v,q=rat(lp.x)
                assert min(v)>=0 and np.array_equal(H.T@v,q*bb)
                horn.append(list(map(int,np.flatnonzero(v))))
assert len(horn)==8499
hc=np.full((len(horn),max(map(len,horn))),84,dtype=np.int16)
for j,s in enumerate(horn): hc[j,:len(s)]=s

def possible(t):
    ban={e for m,side in zip(t,gap) for j,es in enumerate(side) if not m>>j&1 for e in es}
    J=np.array(sorted(set(range(84))-ban),dtype=int)
    M=B[:,J]; k=len(J)
    if not M.sum(axis=1).any(): return J
    r=linprog(np.r_[np.zeros(k),-np.ones(k)],A_ub=np.c_[-np.eye(k),np.eye(k)],
              b_ub=np.zeros(k),A_eq=np.c_[M,np.zeros_like(M)],b_eq=np.zeros(42),
              bounds=[(0,None)]*k+[(0,1)]*k,method='highs')
    assert r.success
    x,_=rat(r.x[:k]); y,_=rat(-r.eqlin.marginals); stress=M.T@y
    assert min(x)>=0 and not (M@x).any() and min(stress)>=0 and np.all((x>0)!=(stress>0))
    return J[x>0]
def ker(T):
    n=T.shape[1]; p=1009; G=T.copy()%p; piv=[]
    for j in range(n):
        h=len(piv); nz=np.flatnonzero(G[h:,j])
        if not len(nz): continue
        i=h+int(nz[0]); G[[i,h]]=G[[h,i]]
        w=G[h]*pow(int(G[h,j]),-1,p)%p
        G=(G-G[:,j,None]*w)%p; G[h]=w; piv.append(j)
    free=sorted(set(range(n))-set(piv)); Z=np.zeros((n,len(free)),dtype=np.int64)
    Z[free,range(len(free))]=1; Z[piv,:]=-G[:len(piv),free]
    U=(Z+p//2)%p-p//2
    if not (T@U).any(): return U
    from sympy import ZZ
    from sympy.polys.matrices import DomainMatrix
    K=DomainMatrix.from_list(T.tolist(),ZZ).nullspace().to_Matrix()
    rows=[]
    for i in range(K.rows):
        v=list(map(int,K.row(i))); g=math.gcd(*v); rows.append([x//g for x in v])
    U=np.array(rows,dtype=np.int64).reshape(-1,n).T
    assert not (T@U).any()
    return U
def prim(x):
    x=tuple(map(int,x)); g=math.gcd(*x)
    return tuple(a//g for a in x) if g else None
def bits(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b
def mins(sets):
    out=[]
    for s in sorted(set(sets),key=lambda s:(s.bit_count(),s)):
        if not any((s&w)==w for w in out): out.append(s)
    return out
def atoms(t,J,U):
    C=ker(B[:,J])
    G,ix0,inv=np.unique(C,axis=0,return_index=True,return_inverse=True)
    loc={g.tobytes():j for j,g in enumerate(G)}; pairs={}
    for a,g in enumerate(G):
        for b,s in enumerate(G[a:]+g,a):
            c=loc.get(s.tobytes())
            if c is not None: pairs.setdefault(c,(a,b))
    ids=sorted(set(range(len(G)))-pairs.keys()); k=len(ids)
    assert k<=63
    unit=np.eye(k,dtype=np.int64); ff={c:unit[j] for j,c in enumerate(ids)}
    def expand(c):
        if c not in ff:
            a,b=pairs[c]; ff[c]=expand(a)+expand(b)
        return ff[c]
    F=np.array([expand(i) for i in range(len(G))])
    P=A[J[ix0[ids]]]@U
    assert np.array_equal(F@G[ids],G) and np.array_equal(F[inv]@P,A[J]@U)
    T=B[:,J]@F[inv]
    assert not (T@G[ids]).any() and not (T@P).any()
    masks=np.zeros(85,dtype=np.uint64)
    masks[J]=np.array([sum(1<<int(i) for i in np.flatnonzero(row)) for row in F[inv]],dtype=np.uint64)
    positive=list(map(int,np.unique(np.bitwise_or.reduce(masks[hc],axis=1))))
    positive.extend(int(masks[i]|masks[l]) for m,side in zip(t,gap)
                    for j,(i,l) in enumerate(side) if m>>j&1)
    return P,T,mins(positive)

@lru_cache(None)
def bank(d,stage):
    if stage==0:
        X=[v for v in itertools.product((-1,0,1),repeat=d) if any(v)]
    else:
        X=[v for v in itertools.product(range(-2,3),repeat=d) if any(abs(x)==2 for x in v)]
    return np.array(X,dtype=np.int16)
@lru_cache(None)
def rel(n,p):
    if 2**len(p)*3**len(n)>90000: return ()
    out=[]
    for hi in itertools.product(range(2),repeat=len(p)):
        cap=sum(a*b for a,b in zip(p,hi))
        for lo in itertools.product(range(3),repeat=len(n)):
            e=sum(a*b for a,b in zip(n,lo))-cap
            if e>0 and not any(l and w<e for l,w in zip(lo,n)):
                out.append((tuple((i,l) for i,l in enumerate(lo) if l),
                            tuple(v+1 for v in hi)))
    return tuple(out)
def test(P,T,positive):
    k,d=P.shape; top=2*k
    lit=lambda i,h:int(i+1+(h-1)*k)
    cl=[[-lit(i,2),lit(i,1)] for i in range(k)]
    for m in positive: cl.append([lit(i,1) for i in bits(m)])
    eq={r for z in T if (r:=prim(z)) is not None}
    eq|={tuple(-a for a in r) for r in eq}
    def installrows(cl,rs):
        for r in rs:
            n=sorted((-a,i) for i,a in enumerate(r) if a<0)
            p=sorted((a,i) for i,a in enumerate(r) if a>0)
            for lower,upper in rel(tuple(a for a,i in n),tuple(a for a,i in p)):
                cl.append([-lit(n[j][1],v) for j,v in lower]+[lit(i,v) for (a,i),v in zip(p,upper)])
    installrows(cl,eq)
    # At a lex-maximal integral anchor there are no improving moves
    # and at most two distinct descending moves in a fiber of size <=3.
    # Dominance removal is needed only for efficiency, never soundness.
    down=[]; oldup=set()
    def moves(stage):
        nonlocal top
        vv=bank(d,stage); W=-vv@P.T
        ok=np.max(W,axis=1)<=2
        X=vv[ok]; W=W[ok]
        plus=X[np.arange(len(X)),np.argmax(X!=0,axis=1)]>0
        def packed(X):
            b=np.packbits(X,axis=1,bitorder="little")
            return np.pad(b,((0,0),(0,8-b.shape[1]))).copy().view('<u8').ravel()
        p=packed(W>=1); q=packed(W>=2)
        ds=lambda a,b: [-lit(i,1) for i in bits(a&~b)]+[-lit(i,2) for i in bits(b)]
        pp=[(int(a),int(b)) for a,b in zip(p[plus],q[plus])]
        for a,b in sorted(set(pp),key=lambda m:m[0].bit_count()+m[1].bit_count()):
            if (a,b) in oldup: continue
            oldup.add((a,b)); cl.append(ds(a,b))
        for a,b in zip(p[~plus],q[~plus]):
            top+=1; down.append(top); cl.append(ds(int(a),int(b))+[top])
        if len(down)>2:
            card=CardEnc.atmost(down,bound=2,top_id=top,encoding=EncType.seqcounter)
            cl.extend(card.clauses); top=card.nv
    moves(0)
    with Solver(name='g4',bootstrap_with=cl) as sol:
        if not sol.solve(): return 'unit moves',0
        cl.clear()
        # Derive short integer threshold implications before demanding
        # any additional moves or querying a rational balance separator.
        extra=set()
        ee=list(eq)
        for u,v in itertools.combinations(ee,2):
            for i,(a,b) in enumerate(zip(u,v)):
                if a*b>=0: continue
                r=prim([abs(b)*x+abs(a)*y for x,y in zip(u,v)])
                if r and sum(x!=0 for x in r)<=6: extra.add(r)
        installrows(cl,extra-eq)
        for c in cl: sol.add_clause(c)
        if not sol.solve(): return 'short relations',0
        cl.clear()
        if d<=6:
            moves(1)
            for c in cl: sol.add_clause(c)
            if not sol.solve(): return 'wider moves',0
        for step in range(32):
            yes={i for i in sol.get_model() if 0<i<=2*k}
            lo=np.array([int(i+1 in yes)+int(k+i+1 in yes) for i in range(k)])
            hi=np.where(lo<2,lo,-1)
            r=len(T); err=linprog(np.r_[np.zeros(k),np.ones(2*r)],
                A_eq=np.c_[T,np.eye(r),-np.eye(r)],b_eq=np.zeros(r),
                bounds=[(int(l),None if h<0 else int(h)) for l,h in zip(lo,hi)]+[(0,None)]*(2*r),
                method='highs')
            assert err.success
            if err.fun<1e-7: return 'balanced box',step
            y,_=rat(err.eqlin.marginals)
            for row in (T.T@y,-T.T@y):
                pos=np.flatnonzero(row>0); neg=np.flatnonzero(row<0)
                if np.any(hi[neg]<0): continue
                if sum(int(row[j])*int(hi[j]) for j in neg)+sum(int(row[j])*int(lo[j]) for j in pos)<=0: continue
                sol.add_clause([lit(j,hi[j]+1) for j in neg]+[-lit(j,lo[j]) for j in pos if lo[j]])
                break
            else: raise ArithmeticError("unverified separating clause")
            if not sol.solve(): return 'balance separation',step+1
        return 'limit',32

rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
def cost1(m):
    a=[0]+[j+1 for j in range(7) if m>>j&1]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(a,a[1:]))
cs=list(map(cost1,range(128))); by={}
for i,c in enumerate(cs): by.setdefault(c,[]).append(i)
def cohort(c):
    # Invariant tensor multiplicity permits all three permutations and
    # simultaneous contragredient; no hive-coordinate isomorphism needed.
    return [(a,b,d) for a in range(128) for b in range(a,128)
            for d in by.get(c-cs[a]-cs[b],()) if d>=b
            and (a,b,d)<=tuple(sorted((rev[a],rev[b],rev[d])))]
rng=np.random.default_rng(20261202)
for cv,sample in ((16,1200),(15,400),(14,100),(17,100),(16,10000)):
    co=cohort(cv); hist=Counter(); digest=hashlib.sha256(); misses=[]; cache={}
    tt=[co[i] for i in rng.permutation(len(co))[:sample]]
    for t in tt:
        if time.monotonic()-start>252: break
        J=possible(t)
        mask=np.zeros(85,dtype=bool); mask[J]=True
        if not np.all(np.any(mask[hc],axis=1)):
            hist['forced Horn equality']+=1; continue
        U=ker(A[np.setdiff1d(np.arange(84),J)]); d=U.shape[1]
        if d>7: hist['dimension skipped']+=1; continue
        P,T,positive=atoms(t,J,U)
        if positive==[0]: hist['forced equality']+=1; continue
        key=(tuple(map(tuple,P.tolist())),tuple(map(tuple,T.tolist())),tuple(positive))
        if key not in cache: cache[key]=test(P,T,positive)
        outcome,n=cache[key]; hist[outcome]+=1
        if outcome not in ('balanced box','limit'): digest.update(bytes(t))
        elif len(misses)<5: misses.append((t,d,outcome,n))
    print("cost",cv,"tested",sum(hist.values()),"of",len(co),
          "full S3 and simultaneous-duality orbits; outcomes",sorted(hist.items()),
          "strict exclusion digest",digest.hexdigest(),"first unresolved",misses,
          "seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>252: break
```
