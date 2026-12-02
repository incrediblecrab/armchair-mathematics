```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
import numpy as np
import sympy as sp
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
from sympy.combinatorics import Permutation, PermutationGroup

# The failed extension used just one 63-point action of G2(2). Enumerate
# ALL its degree-36 and degree-63 coset actions before attempting extension.
def pg(gs):
    return PermutationGroup([Permutation(list(p)) for p in gs])
def small(stream,target):
    if target==1: return []
    H=None; out=[]
    for p in stream:
        t=Permutation(list(p))
        if t.is_identity or (H is not None and H.contains(t)): continue
        out.append(p); H=pg(out)
        s=H.order()
        assert target%s==0,(target,s)
        if s==target: return out
    raise AssertionError(("incomplete generators",target))
def tab(p): return bytes.maketrans(bytes(range(len(p))),p)
def mul(p,q): return q.translate(tab(p))
def inv(p): return bytes(range(len(p))).translate(bytes.maketrans(p,bytes(range(len(p)))))
def conjugator(p):
    t,pi=tab(p),inv(p)
    return lambda x: pi.translate(tab(x.translate(t)))
def components(maps,n):
    if not maps: return np.arange(n)
    v=np.stack(maps,axis=1).astype(np.int32)
    ptr=np.arange(0,v.size+1,v.shape[1],dtype=np.int32)
    return connected_components(csr_matrix((np.ones(v.size,np.int8),v.ravel(),ptr),
                                           shape=(n,n)),directed=False)[1]

v=np.arange(256,dtype=int)
a,b,u,w=v&1,(v>>1)&1,(v>>2)&7,v>>5
dot=np.array([[(i&j).bit_count()%2 for j in range(8)] for i in range(8)])
def cross(i,j):
    return sum(((((i>>((k+1)%3))&(j>>((k+2)%3)))^
                 ((i>>((k+2)%3))&(j>>((k+1)%3))))&1)<<k for k in range(3))
cr=np.array([[cross(i,j) for j in range(8)] for i in range(8)])
col=lambda a:a[:,None]
T=((col(a)*a^dot[col(u),w]) |
   ((col(b)*b^dot[col(w),u])<<1) |
   ((col(a)*u^col(u)*b^cr[col(w),w])<<2) |
   ((col(w)*a^col(b)*w^cr[col(u),u])<<5))
sq=T.diagonal()
P=sorted({min(int(i),int(i)^3) for i in v[(sq==v)&(v!=0)&(v!=3)]})
Z=list(map(int,v[(v!=0)&(sq==0)]))
X=[0]+P+Z
ix={t:i for i,t in enumerate(X)}
def octauto(e,A):
    x,y,z=A
    U=[e,e^3,x,y,z,T[y,z],T[z,x],T[x,y]]
    p=np.array([0],int)
    for t in U: p=np.concatenate((p,p^t))
    assert np.array_equal(T[np.ix_(p,p)],p[T])
    return bytes([0]+[ix[min(p[i],p[i]^3)] for i in P]+[ix[p[i]] for i in Z])
def frame(e):
    sub=v[(T[e]==v)&(T[:,e]==0)]
    U=[]; space={0}
    for t in sub:
        if t not in space: U.append(t); space|={s^t for s in space}
    assert len(U)==3
    return U
K=small([octauto(1,(8,16,4)),octauto(1,(4,12,16)),octauto(2,(32,64,128))]
        +[octauto(t,frame(t)) for t in P],12096)

e=bytes(range(100))
elts=[e]; idx={e:0}
for q in elts:
    for t in K:
        p=mul(t,q)
        if p not in idx: idx[p]=len(elts); elts.append(p)
N=len(elts)
assert N==12096
ids=np.arange(N,dtype=np.int16)
unit=ids[:1]
A=np.frombuffer(b"".join(elts),np.uint8).reshape(N,100)
base=[]; fix=ids
while len(fix)>1:
    j=int(np.argmin((A[fix]==np.arange(100)).sum(axis=0)))
    base.append(j); fix=fix[A[fix,j]==j]
I=[idx[t] for t in K]
iv=np.array([idx[inv(t)] for t in elts],np.int16)
def pack(parts):
    out=np.asarray(parts[0],np.int64)
    for a in parts[1:]: out=100*out+a
    return out
keys=pack([A[:,j] for j in base])
order=np.argsort(keys); keys=keys[order]
assert len(np.unique(keys))==N and len(base)<=8
def prod(x,y):
    return order[np.searchsorted(keys,pack([A[x,A[y,j]] for j in base]))].astype(np.int16)
@lru_cache(maxsize=256)
def right(t): return prod(ids,t)
@lru_cache(maxsize=128)
def left(t): return prod(t,ids)
@lru_cache(maxsize=100)
def conj(t): return right(int(iv[t]))[left(t)]
def normalizer(H,gens):
    inside=np.zeros(N,bool); inside[H]=True
    norm=np.ones(N,bool)
    for t in gens: norm &= inside[prod(right(t),iv)]
    return ids[norm]
def extend(H,gs,cap):
    seen=np.zeros(N,bool); seen[H]=True
    maps=[right(int(t)) for t in gs]
    front=H; n=len(H)
    while len(front):
        u=np.concatenate([f[front] for f in maps])
        front=np.unique(u[~seen[u]])
        n+=len(front)
        if n>cap: return None
        seen[front]=True
    return ids[seen]
def gensfor(H):
    gs=[]; J=unit
    for v in H:
        if v in J: continue
        gs.append(int(v)); J=extend(J,gs,len(H))
        if len(J)==len(H): break
    assert np.array_equal(J,H)
    return gs

# Every order-192 subgroup contains a Sylow 2-subgroup of G; every
# order-336 subgroup contains a Sylow 7-subgroup of G (both up to conjugacy).
S=unit; sg=[]
while len(S)<64:
    norm=normalizer(S,sg)
    z=norm[(~np.isin(norm,S)) & np.isin(prod(norm,norm),S)]
    t=int(z[0]); sg.append(t)
    S=np.sort(np.concatenate([S,prod(S,t)]))
assert len(S)==64
pow7=ids
for _ in range(6): pow7=prod(pow7,ids)
t=int(np.flatnonzero(pow7[1:]==0)[0])+1
C7=extend(unit,[t],7)
assert len(C7)==7
def overgroups(H,hs,target):
    queue=[]; known=set(); result=[]
    cgens=[conj(t) for t in I]
    def register(H,gs):
        key=H.tobytes()
        if key in known: return
        known.add(key); orb=[H]
        for J in orb:
            for f in cgens:
                L=np.sort(f[J]); key=L.tobytes()
                if key not in known: known.add(key); orb.append(L)
        queue.append((H,gs))
    register(H,hs)
    for H,hs in queue:
        if len(H)==target: result.append(H); continue
        ns=gensfor(normalizer(H,hs))
        maps=[f(t) for t in hs for f in (left,right)]+[conj(t) for t in ns]
        tag=components(maps,N)
        for t in np.unique(tag,return_index=True)[1]:
            t=int(t)
            if t in H: continue
            gs=hs+[t]; J=extend(H,gs,target)
            if J is not None and target%len(J)==0: register(J,gs)
    return result
H36=overgroups(C7,[t],336)
H63=overgroups(S,sg,192)
print("G2(2) complete coset-action class counts (degree 36,63):",
      len(H36),len(H63),flush=True)
def action(H):
    cs=np.full(N,-1,int); R=[]
    for i in range(N):
        if cs[i]>=0: continue
        cs[prod(i,H)]=len(R); R.append(i)
    assert len(R)*len(H)==N
    return [cs[left(j)[R]] for j in I]

def options(lab,i,j,lo,hi,target):
    out=[(np.zeros((100,100),bool),0)]
    for h in np.unique(lab[i,lo:hi]):
        s,t=np.argwhere(lab==h)[0]
        ht=lab[t,s]
        if s==t or (i==j and ht<h): continue
        M=(lab==h)|(lab==ht)
        k=int(M[i,lo:hi].sum())
        out += [(S|M,n+k) for S,n in out if n+k<=target]
    return [S for S,n in out if n==target]

def rooted_iso(D):
    nb=np.stack([np.flatnonzero(row) for row in D])
    def rec(A,B):
        while True:
            dic={}
            def refine(C):
                keys=np.column_stack((C,np.sort(C[nb],axis=1)))
                return np.fromiter((dic.setdefault(t.tobytes(),len(dic)) for t in keys),
                                   np.int16,count=100)
            n=len(set(A)); a,b=refine(A),refine(B)
            cnt=np.bincount(a,minlength=len(dic))
            if not np.array_equal(cnt,np.bincount(b,minlength=len(dic))): return None
            A,B=a,b
            if len(dic)==n: break
        if n==100:
            p=np.argsort(B)[A]
            return bytes(p.tolist()) if np.array_equal(D[np.ix_(p,p)],D) else None
        h=min((i for i in range(n) if cnt[i]>1),key=lambda i:(cnt[i],i))
        aa=A.copy(); aa[np.flatnonzero(A==h)[0]]=100
        for j in np.flatnonzero(B==h):
            bb=B.copy(); bb[j]=100
            p=rec(aa,bb)
            if p is not None: return p
    A=np.zeros(100,np.int16); B=A.copy(); A[0]=1; B[1]=1
    return rec(A,B)

def find_extension():
    root=np.zeros((100,100),bool); root[0,1:37]=True; root[1:37,0]=True
    for i,U in enumerate(H36):
        for j,V in enumerate(H63):
            ka=[np.r_[0,a+1,b+37] for a,b in zip(action(U),action(V))]
            lab=components([(100*p[:,None]+p).ravel() for p in ka],10000).reshape(100,100)
            opts=[options(lab,1,1,1,37,14),options(lab,1,37,37,100,21),
                  options(lab,37,37,37,100,24)]
            print("Point-stabilizer actions",i,j,"block choices",list(map(len,opts)),flush=True)
            Knew=[bytes(p.tolist()) for p in ka]
            for A,B,C in product(*opts):
                D=root|A|B|C
                if not (D.sum(axis=1)==36).all(): continue
                E=D.astype(np.int16)@D.astype(np.int16)
                if not ((E[D]==14).all() and (E[~D&~np.eye(100,dtype=bool)]==12).all()): continue
                p=rooted_iso(D)
                if p is not None and pg(Knew+[p]).order()==1209600:
                    return Knew,p,D
    return None

result=find_extension()
if result is None:
    print("All point-stabilizer pairs exhausted; no verified J2 action to screen.")
    raise SystemExit
K,p,D=result
Aut=small(K+[p],1209600)
K0=small((bytes(t.array_form) for t in pg(K).derived_subgroup().generators),6048)
J=small(K0+[conjugator(p)(q) for q in K0],604800)
groups=[("J2",604800,J),("J2:2",1209600,Aut)]
print("Reconstructed srg(100,36,14,12); generators as image bytes:",
      {name:[t.hex() for t in gg] for name,_,gg in groups},flush=True)

counts=defaultdict(Counter); misses=[]; arrays=defaultdict(list)
def layers(T):
    L=np.full(len(T),-1,int); L[0]=d=0; front=L==0
    while True:
        front=T[front].any(axis=0)&(L<0)
        if not front.any(): return L,d
        d+=1; L[front]=d
def screen(Y,act,tag):
    Y=sorted(set(Y)); index={v:i for i,v in enumerate(Y)}
    def images(f,X,ix):
        return np.fromiter((ix[f(v)] for v in X),np.int32,count=len(X))
    status=[]
    for name,G,gg in groups:
        qq=[images(act(t),Y,index) for t in gg]
        label=components(qq,len(Y))
        for orb in np.unique(label):
            pos=np.flatnonzero(label==orb); n=len(pos)
            if n<6 or n*n>12*G: continue
            X=[Y[j] for j in pos]; ix={v:i for i,v in enumerate(X)}
            q=[np.searchsorted(pos,w[pos]) for w in qq]
            U=[None]*n; U[0]=e; order=[0]
            tg=[tab(t) for t in gg]
            for i in order:
                for t,w in zip(tg,q):
                    j=w[i]
                    if U[j] is None: U[j]=U[i].translate(t); order.append(j)
            assert len(order)==n and G%n==0
            def schreier():
                for i in order:
                    for t,w in zip(tg,q):
                        j=w[i]; z=U[i].translate(t)
                        if z!=U[j]: yield mul(inv(U[j]),z)
            stab=small(schreier(),G//n)
            raw=components([images(act(t),X,ix) for t in stab],n)
            _,first,row=np.unique(raw,return_index=True,return_inverse=True)
            ordidx=np.argsort(first); rr=first[ordidx]; row=np.argsort(ordidx)[row]
            r=len(rr); status.append((name,n,r))
            if not 6<=r<=12: continue
            C=counts[name]; C["eligible_actions"]+=1
            tr=[]; P=np.empty((r,r,r),np.int32)
            for a,j in enumerate(rr):
                v=images(act(U[j]),X,ix)
                assert v[0]==j
                tr.append(int(row[np.flatnonzero(v==0)[0]]))
                P[:,a,:]=np.bincount(r*row+row[v],minlength=r*r).reshape(r,r)
            assert all(tr[tr[i]]==i for i in range(r))
            if any(tr[i]==i and layers(P[i])[1]==r-1 for i in range(1,r)):
                C["metric"]+=1; continue
            unions=[()]
            for i in range(1,r):
                if tr[i]<i: continue
                a=tuple(sorted({i,tr[i]}))
                unions += [I+a for I in unions if len(I)+len(a)<=r-5]
            for I in unions[1:]:
                C["unions"]+=1
                T=P[list(I)].sum(axis=0); L,d=layers(T)
                if (L<0).any(): C["disconnected"]+=1; continue
                if d<5: C["short"]+=1; continue
                M=np.stack([T[:,L==j].sum(axis=1) for j in range(d+1)],axis=1)
                Q=[M[L==j][0] for j in range(d+1)]
                bad=next((j for j in range(d+1) if not (M[L==j]==Q[j]).all()),None)
                if bad is not None:
                    C["nonDR"]+=1
                    if len(misses)<6:
                        misses.append((name,tag,n,r,I,d,bad,np.unique(M[L==bad],axis=0).tolist()))
                    continue
                b=tuple(int(Q[j][j+1]) for j in range(d))
                c=tuple(int(Q[j][j-1]) for j in range(1,d+1))
                C["DR"]+=1
                arrays[b,c].append((name,tag,n,r,X[0],tuple(X[rr[i]] for i in I)))
    print(tag,"degree/rank:",status,flush=True)

def tuple_action(p): return lambda x: tuple(p[i] for i in x)
def set_action(p): return lambda x: tuple(sorted(p[i] for i in x))
for directed in (False,True):
    for adj in (False,True):
        screen(((i,j) for i in range(100) for j in range(100) if i!=j and
                (directed or i<j) and D[i,j]==adj),
               tuple_action if directed else set_action,("pair",directed,adj))
def orbit(v,ff,cap):
    seen={v}; Q=[v]
    for x in Q:
        for f in ff:
            y=f(x)
            if y not in seen: seen.add(y); Q.append(y)
        if len(seen)>cap: return None
    return seen
local={bytes(t) for t in pg(K).generate_schreier_sims(af=True)}
local={v for v in local if v!=e and mul(v,v)==e}
while local:
    v=min(local)
    local-=orbit(v,[conjugator(t) for t in K],12096)
    O=orbit(v,[conjugator(t) for t in Aut],5400)
    if O is None: continue
    local-=O
    screen(O,conjugator,("involutions",len(O)))
    if len(O)!=315: continue
    O=sorted(O); ix={a:i for i,a in enumerate(O)}
    lines=set()
    for i,a in enumerate(O):
        for j in range(i):
            c=mul(a,O[j])
            if c in ix: lines.add(tuple(sorted((i,j,ix[c]))))
    print("315-class triples {a,b,ab}:",len(lines),flush=True)
    def induced(t):
        f=conjugator(t)
        return [ix[f(v)] for v in O]
    screen(lines,lambda t:set_action(induced(t)),"315-class lines")
    flags=[(a,)+tuple(v for v in L if v!=a) for L in lines for a in L]
    def flag_action(t):
        p=induced(t)
        return lambda z:(p[z[0]],)+tuple(sorted((p[z[1]],p[z[2]])))
    screen(flags,flag_action,"315-class incident point-line flags")
    neighbors={i:set() for i in range(315)}
    for L in lines:
        for i,j in combinations(L,2):
            neighbors[i].add(j); neighbors[j].add(i)
    for directed in (False,True):
        screen(((i,j) for i in neighbors for j in neighbors[i] if directed or i<j),
               lambda t:(tuple_action if directed else set_action)(induced(t)),
               ("315-class collinear pair",directed))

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
            if a>0 or b<0: return (p.as_expr(),a,b)
            l,h=f.refine_root(l,h,eps=(h-l)/8)
    return f.as_expr(),(lo,hi),[(i,delta(i,d-1),delta(i,d)) for i in range(d//2+1,d-1)],delta(d-1,d)
print("Totals:",{n:dict(c) for n,c in counts.items()},"failed layer witnesses:",misses)
for (b,c),ids in arrays.items():
    print("array",b,c,"number",len(ids),"source",ids[0],"certificate",certificate(b,c))
```
