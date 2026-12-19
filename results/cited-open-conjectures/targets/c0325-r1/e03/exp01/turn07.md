```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict
from math import comb
from time import monotonic
import numpy as np
from pysat.solvers import Solver
import signal

def bits(m):
    while m:
        h=m&-m
        yield h.bit_length()-1
        m^=h

def full(n,L):
    return tuple(L)+tuple(m for i,j in combinations(range(n),2)
        for m in ((1<<i)|(1<<j),) if not any(s&m==m for s in L))

def signature(n,L):
    return tuple((i==0,tuple(sorted((l&1,l.bit_count()) for l in L if l>>i&1)))
                 for i in range(n))

def iso(L,M,u,v):
    groups=[[i for i in range(len(u)) if u[i]==c] for c in sorted(set(u))]
    targets=[[i for i in range(len(v)) if v[i]==u[g[0]]] for g in groups]
    order=sum(groups,[])
    for blocks in product(*(permutations(t) for t in targets)):
        g=[0]*len(u)
        for i,j in zip(order,(j for t in blocks for j in t)): g[i]=j
        if all(sum(1<<g[i] for i in bits(l)) in M for l in L): return True
    return False

@lru_cache(None)
def geoms(k):
    if k==1: return ((),)
    groups=defaultdict(list)
    for old in geoms(k-1):
        L=full(k,old)
        def extend(i,used,C):
            big=tuple([l for l in old if l not in C]+[l|(1<<k) for l in C])
            u=signature(k+1,big)
            if u[-1]==max(u[1:]):
                bucket=groups[tuple(sorted(u))]
                if all(not iso(big,M,u,v) for M,v in bucket):
                    bucket.append((set(big),u))
            for j in range(i,len(L)):
                if not L[j]&used: extend(j+1,used|L[j],C+(L[j],))
        extend(0,0,())
    return tuple(tuple(sorted(L)) for g in groups.values() for L,_ in g)

@lru_cache(None)
def shapes(k,op):
    out=[]
    for big in geoms(k):
        L=full(k+1,big)
        C=tuple(m>>1 for m in L if m&1)
        S=tuple(m>>1 for m in L if not m&1)
        ds=tuple(tuple(sorted(s.bit_count() for s in S if s>>i&1)) for i in range(k))
        if len(S)<op or max(map(len,ds))>op-2: continue
        if sum(3-m.bit_count() for m in L)<3 and len(L)>1: continue
        typ=(tuple(sorted(c.bit_count() for c in C)),tuple(sorted(s.bit_count() for s in S)))
        pt=tuple((next(c.bit_count() for c in C if c>>i&1),ds[i]) for i in range(k))
        out.append((C,S,typ,pt))
    return out

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def run(a,b,stats):
    n=a+b+1
    prof=[(r,s,p) for r in range(a+1) for s in range(b+1) for p in (0,1) if r+s+p>=3]

    @lru_cache(None)
    def excess(A,B,i,j,k):
        # Difference from a uniform configuration; contributions are zero
        # on ordinary lines. Collinear/high-multiplicity exceptions are corrected.
        V=[]
        for r,s,p in prof:
            N=r+s+p
            mel=lang=0
            for h in range(max(0,r+i-A),min(r,i)+1):
                c=C(i,h)*C(A-i,r-h)
                for u in range(max(0,s+j-B),min(s,j)+1):
                    t=h+u+p*k
                    if t<3: continue
                    w=c*C(j,u)*C(B-j,s-u)
                    mel+=w*(3-t-C(t,2)+(N if t==N else 0))
                    f=3*t-6*C(t,2)
                    if 3*t>2*N:
                        d=N-t
                        low=max(t+2*t*d-C(d,2),t+t*d+(t if d else 0))
                        f+=max(0,N*(N+3)-3*low)
                    lang+=w*f
            V.extend((mel,lang))
        return np.array(V,dtype=np.int64)

    @lru_cache(None)
    def generic(A,B):
        out=[]
        for r,s,p in prof:
            N=r+s+p
            w=C(A,r)*C(B,s)
            out.extend((w*(C(N,2)-3),w*(6*C(N,2)-N*(N+3))))
        return np.array(out,dtype=np.int64)

    @lru_cache(None)
    def part(A,B,T,side):
        cl,st=T
        v=np.zeros(len(prof)*2,dtype=np.int64)
        for c,h in Counter(cl).items():
            v+=h*excess(A,B,0 if side else c,c if side else 0,1)
        for c,h in Counter(st).items():
            v+=h*excess(A,B,1 if side else c,c if side else 1,0)
        return v

    @lru_cache(None)
    def total(A,B,T,U):
        # When evaluating on a population with one point removed, a
        # formerly full-color line may exceed the new population. Those
        # cases are avoided by applying size changes first.
        return generic(A,B)+part(A,B,T,0)+part(A,B,U,1)

    @lru_cache(None)
    def modes(T,U,pt,side):
        cl,st=(U if side else T)
        ds,other=(a if side else b),(T if side else U)
        c,leaves=pt
        k=a if not side else b
        bins=Counter(other[1])
        out=set()
        def visit(keys,rem,t):
            if not keys:
                if not t: return
                # Exactly determine the spectrum after deleting this point:
                # shrink its class and all incident leaf stars; a star
                # which loses its center becomes a monochromatic line.
                A,B=(a,b-1) if side else (a-1,b)
                newcl=list(cl); newcl.remove(c)
                if c>1: newcl.append(c-1)
                newst=list(st)
                for h in leaves:
                    newst.remove(h)
                    if h>2: newst.append(h-1)
                newother=list(other[1])
                for h in t: newother.remove(h)
                NT=(tuple(sorted(newcl)),tuple(sorted(newst)))
                NU=(other[0],tuple(sorted(newother)))
                left=total(A,B,NU,NT) if side else total(A,B,NT,NU)
                for h,j in Counter(t).items():
                    left=left+j*excess(A,B,h if side else 0,0 if side else h,0)
                allsum=total(a,b,T,U)
                if np.all(left>=0) and np.all(allsum>=left):
                    out.add(t)
                return
            h,*later=keys
            for j in range(min(bins[h],rem//h)+1):
                visit(later,rem-j*h,t+(h,)*j)
        visit(sorted(bins),ds-len(leaves),())
        return out

    @lru_cache(None)
    def menus(S,cap):
        ans=[]
        def rec(start,t,occ,w):
            if t: ans.append((t,tuple(sorted(S[j].bit_count() for j in t))))
            for j in range(start,len(S)):
                m=S[j]
                if not m&occ and w+m.bit_count()<=cap:
                    rec(j+1,t+(j,),occ|m,w+m.bit_count())
        rec(0,(),0,0)
        return ans

    @lru_cache(None)
    def lineeq(l):
        pairs=list(combinations(bits(l),2)); ext=list(bits(((1<<n)-1)^l))
        if len(pairs)<2 or len(ext)<2: return ()
        i,j=pairs[0]; z=ext[0]
        return tuple(D[i,j,z]^D[x,y,z]^D[i,j,w]^D[x,y,w]
                     for x,y in pairs[1:] for w in ext[1:])

    D={}
    for v,(i,j,k) in enumerate(combinations(range(n),3),1):
        for x,y,z in ((i,j,k),(j,k,i),(k,i,j)):
            D[x,y,z]=1<<v; D[x,z,y]=(1<<v)|1

    def add(bs,eq,why):
        for x in eq:
            w=why
            while x>1:
                h=x.bit_length()-1
                if h not in bs:
                    bs[h]=(x,w)
                    break
                y,z=bs[h]; x^=y; w|=z
            if x==1: return w

    def gp(L,bs):
        d=dict(D)
        for m in L:
            for t in permutations(bits(m),3): d[t]=None
        sub={}
        def reduce(x):
            z=x&1
            for i in bits(x&~1): z^=sub.get(i,1<<i)
            return z
        for i in sorted(bs): sub[i]=reduce(bs[i][0]^(1<<i))
        for t,x in d.items():
            if x is not None: d[t]=reduce(x)
        aux=C(n,3)+1
        cnf=[[1]]
        @lru_cache(None)
        def lit(x):
            nonlocal aux
            if x&1: return -lit(x^1)
            if not x: return -1
            h=x&-x; u=h.bit_length()
            if x==h: return u
            v=lit(x^h); aux+=1; w=aux
            cnf.extend([[-u,-v,-w],[u,v,-w],[u,-v,w],[-u,v,w]])
            return w
        for z in range(n):
            for i,j,k,l in combinations((i for i in range(n) if i!=z),4):
                q=[]
                for u,v,w,x,h in ((i,j,k,l,0),(i,k,j,l,1),(i,l,j,k,0)):
                    A,B=d[z,u,v],d[z,w,x]
                    if A is not None and B is not None: q.append(A^B^h)
                if q and len(q)==1: return False
                if len(q)==2:
                    v=q[0]^q[1]
                    if v==0: return False
                    if v!=1: cnf.append([lit(v)])
                if len(q)==3:
                    u,v=q[0]^q[1],q[0]^q[2]
                    if u==1 or v==1 or u^v==1: continue
                    if u==v==0: return False
                    cnf.append([lit(u),lit(v)])
        with Solver(name='g4',bootstrap_with=cnf) as so: return so.solve()

    @lru_cache(None)
    def twins(k,C,S):
        out=[]
        for i,j in combinations(range(k),2):
            def sw(m): return m^((1<<i)|(1<<j)) if (m>>i^m>>j)&1 else m
            if all(sw(c) in C for c in C) and all(sw(s) in S for s in S):
                out.append((i,j,tuple(S.index(sw(s)) for s in S)))
        return out

    def pack(A,B):
        ac,ar,T,ap=A; bc,br,U,bp=B
        allmenus=[]
        for side,(pts,S,op) in enumerate(((ap,br,b),(bp,ar,a))):
            for pt in pts:
                ok=modes(T,U,pt,side)
                if not ok: return
                mm=[t for t,z in menus(S,op-len(pt[1])) if z in ok]
                if not mm: return
                allmenus.append(mm)
        stats['local_pass']+=1
        L=[]; key={}; dec=[]; cnf=[]; rows=[]; cells=[[] for _ in range(a*b)]
        for side,(pts,S,off) in enumerate(((ap,br,0),(bp,ar,a))):
            for j,s in enumerate(S):
                group=[]
                for i in range(len(pts)):
                    if not any(j in t for t in allmenus[off+i]): continue
                    v=len(L)+1; key[side,j,i]=v; group.append(v); dec.append((side,j,i))
                    L.append(((s<<a)|(1<<i)) if not side else (s|(1<<(a+i))))
                    for h in bits(s): cells[i*b+h if not side else h*b+i].append(v)
                if not group: return
                rows.append(group)
        cnf+=rows
        for g in rows+cells: cnf.extend([[-x,-y] for x,y in combinations(g,2)])
        aux=len(L)
        for side,(pts,S,off) in enumerate(((ap,br,0),(bp,ar,a))):
            for i in range(len(pts)):
                vals=allmenus[off+i]
                mm=[]
                for t in vals:
                    aux+=1; mm.append(aux)
                    for j in t: cnf.append([-aux,key[side,j,i]])
                cnf.append(mm)
                for j in range(len(S)):
                    if (side,j,i) in key:
                        cnf.append([-key[side,j,i]]+[v for v,t in zip(mm,vals) if j in t])
                cnf.extend([[-x,-y] for x,y in combinations(mm,2)])
        for k,Cc,S,srcside in ((a,ac,ar,1),(b,bc,br,0)):
            for i,j,t in twins(k,Cc,S):
                gate=None
                for v,(sd,h,l) in enumerate(dec,1):
                    u=key[(sd,t[h],l) if sd==srcside else (sd,h,j if l==i else i if l==j else l)]
                    if v>=u: continue
                    pre=[] if gate is None else [-gate]
                    cnf.append(pre+[-v,u])
                    aux+=1; cnf.extend([pre+[v,u,aux],pre+[-v,-u,aux]])
                    gate=aux
        p=1<<(n-1)
        F=[p|s for s in ac]+[p|(s<<a) for s in bc]
        base={}
        for m in F:
            if add(base,lineeq(m),0) is not None: return
        with Solver(name='g4',bootstrap_with=cnf) as so:
            first=True
            while so.solve():
                if first: stats['with_packing']+=1; first=False
                stats['examined']+=1
                model=so.get_model()
                sel=[v for v in range(1,len(L)+1) if model[v-1]>0]
                bs=base.copy(); bad=None
                for v in sorted(sel,key=lambda v:-L[v-1].bit_count()):
                    bad=add(bs,lineeq(L[v-1]),1<<v)
                    if bad is not None: break
                if bad is not None:
                    so.add_clause([-v for v in bits(bad)])
                else:
                    stats['parity_pass']+=1
                    ll=F+[L[v-1] for v in sel]
                    if gp(ll,bs):
                        stats['oriented']+=1
                        if stats['oriented']<=4: print("ORIENTED",a,b,sorted(ll),flush=True)
                    so.add_clause([-v for v in sel])
    AA=shapes(a,b); BB=shapes(b,a)
    ga=defaultdict(list); gb=defaultdict(list)
    for i,A in enumerate(AA): ga[A[2]].append(i)
    for j,B in enumerate(BB): gb[B[2]].append(j)
    print("SHAPES",a,b,len(AA),len(BB),len(ga),len(gb),flush=True)
    feasible=[]
    for T,I in ga.items():
        for U,J in gb.items():
            if a==b and T>U: continue
            if sum(T[1])+sum(U[1])>a*b: continue
            if not np.all(total(a,b,T,U)>=0): continue
            for i in I:
                for j in J:
                    if a!=b or T!=U or i<=j: feasible.append((i,j))
    print("SPECTRAL_PASS",a,b,len(feasible),flush=True)
    for i,j in feasible:
        pack(AA[i],BB[j]); stats['finished']+=1

class Expired(Exception): pass
def stop(*unused): raise Expired
signal.signal(signal.SIGALRM,stop)
start=monotonic()
for a,b,cap in [(5,5,4),(5,6,6),(6,6,8),(6,7,12),(7,7,25),(6,8,8),(7,8,48),(8,8,182)]:
    sec=min(cap,int(286-(monotonic()-start)))
    if sec<=0: break
    signal.alarm(sec); t=monotonic(); stats=Counter(); status='complete'
    try: run(a,b,stats)
    except Expired: status='partial'
    finally: signal.alarm(0)
    print("RESULT",a,b,status,dict(stats),round(monotonic()-t,2),flush=True)
```
