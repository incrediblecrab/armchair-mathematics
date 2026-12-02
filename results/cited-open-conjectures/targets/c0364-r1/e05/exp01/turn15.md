```python
import itertools as it, math, time, hashlib
from collections import Counter
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=time.monotonic()
V=[(i,j) for i in range(9) for j in range(9-i)]
vi={p:i for i,p in enumerate(V)}
I=[p for p in V if min(*p,8-sum(p))>0]
D=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def nb(p,k):
    a,b=D[k%6]; return p[0]+a,p[1]+b
E=[]; H=[]; ei={}
for p in V:
    for k in range(3):
        q,r,s=(nb(p,j) for j in (k,k-1,k+1))
        if all(z in vi for z in (q,r,s)):
            ei[p,q]=ei[q,p]=len(E); E.append((p,q))
            row=np.zeros(45,dtype=np.int64)
            for z,c in ((p,1),(q,1),(r,-1),(s,-1)): row[vi[z]]=c
            H.append(row)
H=np.array(H); A=H[:,[vi[p] for p in I]]
B=np.zeros((42,84),dtype=np.int64)
for j,p in enumerate(I):
    for k in range(6): B[2*j:2*j+2,ei[p,nb(p,k)]]=D[k]
assert not (B@H).any()
sides=[[(i,0) for i in range(9)],[(8-i,i) for i in range(9)],[(0,8-i) for i in range(9)]]
gap=[[tuple(i for i,e in enumerate(E) if z in e) for z in side[1:-1]] for side in sides]

@lru_cache(None)
def lr(a,b,c):
    if any(x>y for x,y in zip(a,c)) or sum(a)+sum(b)!=sum(c): return 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    f={}; used=[0]*len(b)
    def rec(h):
        if h==len(cells): return 1
        i,j=cells[h]; out=0
        for v in range(f.get((i-1,j),-1)+1,min(i,f.get((i,j+1),i))+1):
            if used[v]==b[v] or (v and used[v]>=used[v-1]): continue
            used[v]+=1; f[i,j]=v; out+=rec(h+1); used[v]-=1; del f[i,j]
            if out>=2: return 2
        return out
    return rec(0)
horn=[]
for r in range(1,8):
    ss=list(it.combinations(range(1,9),r))
    sh=[tuple(x-i-1 for i,x in reversed(list(enumerate(s)))) for s in ss]
    by={}
    for i,a in enumerate(sh): by.setdefault(sum(a),[]).append(i)
    for i,a in enumerate(sh):
        for j,b in enumerate(sh):
            for h in by.get(sum(a)+sum(b),()):
                if lr(a,b,sh[h])!=1: continue
                bb=np.zeros(45,dtype=np.int64)
                for side,sel in zip(sides,(ss[i],ss[j],tuple(9-z for z in ss[h]))):
                    for z in sel: bb[vi[side[z]]]+=1; bb[vi[side[z-1]]]-=1
                lp=linprog(np.ones(84),A_eq=H.T,b_eq=bb,bounds=(0,None),method='highs')
                assert lp.success
                v=np.rint(lp.x).astype(np.int64)
                assert min(v)>=0 and np.array_equal(H.T@v,bb)
                horn.append(list(map(int,np.flatnonzero(v))))
assert len(horn)==8499
hc=np.full((8499,max(map(len,horn))),84,dtype=np.uint8)
for j,s in enumerate(horn): hc[j,:len(s)]=s

def intvec(x):
    for q in (1,2,3,4,6,12,24,60,120):
        z=np.rint(q*x)
        if np.max(abs(q*x-z),initial=0)<1e-7 and np.max(abs(z),initial=0)<10**8:
            return z.astype(np.int64)
    from fractions import Fraction
    w=[Fraction(float(y)).limit_denominator(10000) for y in x]
    q=math.lcm(*(y.denominator for y in w))
    return np.array([int(y*q) for y in w],dtype=object)
def support(t):
    ban={e for m,side in zip(t,gap) for j,es in enumerate(side) if not m>>j&1 for e in es}
    J=np.array(sorted(set(range(84))-ban),dtype=int)
    M=B[:,J]; k=len(J)
    if not M.sum(axis=1).any(): return J
    r=linprog(np.r_[np.zeros(k),-np.ones(k)],A_ub=np.c_[-np.eye(k),np.eye(k)],
              b_ub=np.zeros(k),A_eq=np.c_[M,np.zeros_like(M)],b_eq=np.zeros(42),
              bounds=[(0,None)]*k+[(0,1)]*k,method='highs')
    assert r.success
    x=intvec(r.x[:k]); w=M.T@intvec(-r.eqlin.marginals)
    assert min(x)>=0 and not (M@x).any() and min(w)>=0 and np.all((x>0)!=(w>0))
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
    from sympy.polys.matrices import DomainMatrix
    from sympy import ZZ
    K=DomainMatrix.from_list(T.tolist(),ZZ).nullspace().to_Matrix()
    rows=[]
    for i in range(K.rows):
        v=list(map(int,K.row(i))); g=math.gcd(*v); rows.append([x//g for x in v])
    U=np.array(rows,dtype=np.int64).reshape(-1,n).T
    assert not (T@U).any()
    return U
@lru_cache(maxsize=120000)
def bits(m):
    if not m: return ()
    b=m&-m
    return (b.bit_length()-1,)+bits(m-b)
def mins(sets):
    out=[]
    for s in sorted(set(sets),key=lambda s:(s.bit_count(),s)):
        if not any((s&w)==w for w in out): out.append(s)
    return out
def atoms(t,J,U):
    C=ker(B[:,J])
    G,first,inv=np.unique(C,axis=0,return_index=True,return_inverse=True)
    loc={g.tobytes():j for j,g in enumerate(G)}; pairs={}
    for a,g in enumerate(G):
        for b,s in enumerate(G[a:]+g,a):
            c=loc.get(s.tobytes())
            if c is not None: pairs.setdefault(c,(a,b))
    ids=sorted(set(range(len(G)))-pairs.keys()); k=len(ids)
    unit=np.eye(k,dtype=np.int64); ff={c:unit[j] for j,c in enumerate(ids)}
    def expand(c):
        if c not in ff:
            a,b=pairs[c]; ff[c]=expand(a)+expand(b)
        return ff[c]
    F=np.array([expand(i) for i in range(len(G))])
    P=A[J[first[ids]]]@U
    assert np.array_equal(F@G[ids],G) and np.array_equal(F[inv]@P,A[J]@U)
    T=B[:,J]@F[inv]
    assert not (T@G[ids]).any() and not (T@P).any()
    assert k<=64
    masks=np.zeros(85,dtype=np.uint64)
    masks[J]=[sum(1<<int(i) for i in np.flatnonzero(row)) for row in F[inv]]
    positive=list(map(int,np.unique(np.bitwise_or.reduce(masks[hc],axis=1))))
    positive.extend(int(masks[i]|masks[l]) for m,side in zip(t,gap)
                    for j,(i,l) in enumerate(side) if m>>j&1)
    return P,T,mins(positive)

def prim(x):
    x=tuple(map(int,x)); g=math.gcd(*x)
    return tuple(a//g for a in x) if g else None
@lru_cache(None)
def rel(n,p):
    if 2**len(p)*3**len(n)>90000: return ()
    out=[]
    for hi in it.product(range(2),repeat=len(p)):
        cap=sum(a*b for a,b in zip(p,hi))
        for lo in it.product(range(3),repeat=len(n)):
            e=sum(a*b for a,b in zip(n,lo))-cap
            if e>0 and not any(l and w<e for l,w in zip(lo,n)):
                out.append((tuple((i,l) for i,l in enumerate(lo) if l),
                            tuple(v+1 for v in hi)))
    return tuple(out)
def extra_rows(eq):
    extra=set()
    for u,v in it.combinations(eq,2):
        for a,b in zip(u,v):
            if a*b>=0: continue
            r=prim([abs(b)*x+abs(a)*y for x,y in zip(u,v)])
            if r and sum(x!=0 for x in r)<=6: extra.add(r)
    return extra-eq

@lru_cache(None)
def bank(d,wide):
    if not wide: vs=list(it.product((-1,0,1),repeat=d))
    else: vs=[v for v in it.product(range(-2,3),repeat=d) if 2 in v or -2 in v]
    X=np.array([v for v in vs if any(v)],dtype=np.int16)
    return X,X[np.arange(len(X)),np.argmax(X!=0,axis=1)]>0
def pack(W):
    a=np.packbits(W,axis=1,bitorder="little")
    return np.pad(a,((0,0),(0,8-a.shape[1]))).copy().view('<u8').ravel()
def pop(W):
    x=W.copy()
    x-=(x>>np.uint64(1))&np.uint64(0x5555555555555555)
    x=(x&np.uint64(0x3333333333333333))+((x>>np.uint64(2))&np.uint64(0x3333333333333333))
    x=(x+(x>>np.uint64(4)))&np.uint64(0x0f0f0f0f0f0f0f0f)
    return (x*np.uint64(0x0101010101010101))>>np.uint64(56)

# Compare demands after removing singleton positive atoms. Start with
# the cheapest bank entries; add others lazily, from exact SAT models.
def certify(P,T,positive):
    k,d=P.shape; top=2*k
    if d>10: return 'dimension limit'
    eq={r for z in T if (r:=prim(z)) is not None}
    eq|={tuple(-a for a in r) for r in eq}
    single=sum(m for m in positive if m.bit_count()==1)
    keep=np.uint64(((1<<k)-1)^single)
    PP=P.astype(np.int16)
    assert np.max(abs(P),initial=0)*2*d<30000
    with Solver(name='g4') as sol:
        add=sol.add_clause
        for i in range(k): add([-k-i-1,i+1])
        for m in positive: add([i+1 for i in bits(m)])
        def rows(rs):
            for r in rs:
                n=sorted((-a,i) for i,a in enumerate(r) if a<0)
                p=sorted((a,i) for i,a in enumerate(r) if a>0)
                for lower,upper in rel(tuple(a for a,i in n),tuple(a for a,i in p)):
                    add([-int(n[j][1]+1+(v-1)*k) for j,v in lower]+
                        [int(i+1+(v-1)*k) for (a,i),v in zip(p,upper)])
        rows(eq)
        def demands(wide):
            V,pos=bank(d,wide); W=-V@PP.T
            ok=np.max(W,axis=1)<=2
            W=W[ok]; q=pack(W>=2); a=pack(W>=1)&keep&~q
            return a,q,pos[ok],pop(a)+pop(q)
        a,b,up,cost=demands(False)
        installed=np.zeros(len(a),dtype=bool)
        down=[]; oldup=set()
        def install(inds):
            nonlocal top
            changed=False
            for j in inds:
                if installed[j]: continue
                installed[j]=True
                u,v=int(a[j]),int(b[j])
                if up[j]:
                    if (u,v) in oldup: continue
                    oldup.add((u,v))
                c=[-i-1 for i in bits(u)]+[-k-i-1 for i in bits(v)]
                if not up[j]:
                    top+=1; down.append(top); c.append(top); changed=True
                add(c)
            if changed and len(down)>2:
                card=CardEnc.atmost(down,bound=2,top_id=top,encoding=EncType.seqcounter)
                sol.append_formula(card.clauses); top=card.nv
        ix=np.argsort(cost,kind="stable")
        install(ix[:min(180,len(ix))])
        if not sol.solve(): return 'short demands'
        rows(extra_rows(eq))
        if not sol.solve(): return 'short relations'
        for stage in range(3):
            if stage==1:
                install(ix[:min(900,len(ix))])
            if stage==2:
                install(ix)
            for j in range(12 if stage<2 else 1):
                if not sol.solve(): return ('lazy ternary' if stage<2 else 'full ternary')
                yes={i for i in sol.get_model() if 0<i<=2*k}
                f=np.uint64(sum(1<<i for i in range(k) if i+1 not in yes))
                g=np.uint64(sum(1<<i for i in range(k) if k+i+1 not in yes))
                valid=((a&f)|(b&g))==0
                new=ix[valid[ix]&~installed[ix]]
                if not len(new): break
                install(new[:32])
        if d<=7:
            a,b,up,cost=demands(True)
            installed=np.zeros(len(a),dtype=bool); ix=np.argsort(cost,kind="stable")
            for j in range(12):
                if not sol.solve(): return 'wider'
                yes={i for i in sol.get_model() if 0<i<=2*k}
                f=np.uint64(sum(1<<i for i in range(k) if i+1 not in yes))
                g=np.uint64(sum(1<<i for i in range(k) if k+i+1 not in yes))
                valid=((a&f)|(b&g))==0
                new=ix[valid[ix]&~installed[ix]]
                if not len(new): break
                install(new[:48])
            install(ix)
            if not sol.solve(): return 'wider'
        for step in range(32):
            yes={i for i in sol.get_model() if 0<i<=2*k}
            lo=np.array([int(i+1 in yes)+int(k+i+1 in yes) for i in range(k)])
            hi=np.where(lo<2,lo,-1); r=len(T)
            err=linprog(np.r_[np.zeros(k),np.ones(2*r)],A_eq=np.c_[T,np.eye(r),-np.eye(r)],
                b_eq=np.zeros(r),bounds=[(int(l),None if h<0 else int(h)) for l,h in zip(lo,hi)]
                +[(0,None)]*(2*r),method='highs')
            assert err.success
            if err.fun<1e-7: return 'balanced box'
            y=intvec(err.eqlin.marginals)
            for row in (T.T@y,-T.T@y):
                pos=np.flatnonzero(row>0); neg=np.flatnonzero(row<0)
                if np.any(hi[neg]<0): continue
                if sum(int(row[j])*int(hi[j]) for j in neg)+sum(int(row[j])*int(lo[j]) for j in pos)<=0: continue
                add([int(j+1+k*hi[j]) for j in neg]+[-int(j+1+k*(lo[j]-1)) for j in pos if lo[j]])
                break
            else: raise ArithmeticError("unverified separating clause")
            if not sol.solve(): return 'balance separation'
        return 'limit'

rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
def cost1(m):
    a=[0]+[j+1 for j in range(7) if m>>j&1]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(a,a[1:]))
cs=list(map(cost1,range(128))); by={}
for i,c in enumerate(cs): by.setdefault(c,[]).append(i)
def cohort(c):
    return [(a,b,d) for a in range(128) for b in range(a,128)
            for d in by.get(c-cs[a]-cs[b],()) if d>=b
            and (a,b,d)<=tuple(sorted((rev[a],rev[b],rev[d])))]
for cv,skip in ((14,418),(13,0),(12,0)):
    co=cohort(cv); hist=Counter(); digest=hashlib.sha256(); misses=[]; cache={}
    for t in co[skip:]:
        if time.monotonic()-start>257: break
        J=support(t)
        mask=np.zeros(85,dtype=bool); mask[J]=True
        if not np.all(np.any(mask[hc],axis=1)):
            outcome='forced Horn equality'
        else:
            U=ker(A[np.setdiff1d(np.arange(84),J)])
            P,T,positive=atoms(t,J,U)
            sig=(P.tobytes(),P.shape,T.tobytes(),tuple(positive))
            if sig not in cache: cache[sig]=certify(P,T,positive)
            outcome=cache[sig]
        hist[outcome]+=1
        if outcome in ('balanced box','limit','dimension limit'): misses.append(t)
        else: digest.update(bytes(t))
    print("cost",cv,"zero-based half-open range",(skip,skip+sum(hist.values())),
          "of",len(co),"histogram",sorted(hist.items()),"unresolved",misses[:12],
          "certified-mask digest",digest.hexdigest(),"elapsed",round(time.monotonic()-start,1),flush=True)
    if skip+sum(hist.values())<len(co): break
```
