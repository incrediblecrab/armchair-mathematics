```python
from collections import Counter, defaultdict
from itertools import combinations, product
import numpy as np
import sympy as sp
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
from sympy.combinatorics import Permutation, PermutationGroup

# Reconstruct J2 and J2:2, neither tested above. The 100-vertex Hall-Janko
# graph has a point stabilizer G2(2) acting on 36 idempotent pairs and 63
# nonzero square-zero elements of the split octonions over F2.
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
def orbit(seed,moves,cap=None):
    seen={seed}; Q=[seed]
    for v in Q:
        for f in moves:
            w=f(v)
            if w not in seen: seen.add(w); Q.append(w)
        if cap is not None and len(Q)>cap: return None
    return seen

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
assert len(P)==36 and len(Z)==63 and np.array_equal(T[3],v)
X=[0]+P+Z
ix={t:i for i,t in enumerate(X)}
def octauto(e,A):
    f=e^3
    x,y,z=A
    U=[e,f,x,y,z,T[y,z],T[z,x],T[x,y]]
    p=np.array([0],int)
    for t in U: p=np.concatenate((p,p^t))
    assert len(set(p))==256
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
N=100; unit=bytes(range(N))
ka=[np.frombuffer(p,np.uint8).astype(int) for p in K]
lab=components([(N*p[:,None]+p).ravel() for p in ka],N*N).reshape(N,N)
AA=slice(1,37); BB=slice(37,100)
def options(i,j,target):
    start,end= ((1,37) if j==1 else (37,100))
    ids=np.unique(lab[i,start:end])
    atoms=[]
    for h in ids:
        s,t=np.argwhere(lab==h)[0]
        ht=lab[t,s]
        if s==t or (i==j and ht<h): continue
        M=(lab==h)|(lab==ht)
        atoms.append((M,int(M[i,start:end].sum())))
    out=[(np.zeros((N,N),bool),0)]
    for M,k in atoms: out += [(S|M,n+k) for S,n in out if n+k<=target]
    return [S for S,n in out if n==target]

root=np.zeros((N,N),bool); root[0,AA]=True; root[AA,0]=True
def rooted_iso(D):
    nb=np.stack([np.flatnonzero(row) for row in D])
    def rec(A,B):
        while True:
            dic={}
            def refine(C):
                keys=np.column_stack((C,np.sort(C[nb],axis=1)))
                return np.fromiter((dic.setdefault(t.tobytes(),len(dic)) for t in keys),
                                   np.int16,count=N)
            n=len(set(A)); a,b=refine(A),refine(B)
            cnt=np.bincount(a,minlength=len(dic))
            if not np.array_equal(cnt,np.bincount(b,minlength=len(dic))): return None
            A,B=a,b
            if len(dic)==n: break
        if n==N:
            p=np.argsort(B)[A]
            return bytes(p.tolist()) if np.array_equal(D[np.ix_(p,p)],D) else None
        h=min((i for i in range(n) if cnt[i]>1),key=lambda i:(cnt[i],i))
        aa=A.copy(); aa[np.flatnonzero(A==h)[0]]=N
        for j in np.flatnonzero(B==h):
            bb=B.copy(); bb[j]=N
            p=rec(aa,bb)
            if p is not None: return p
    A=np.zeros(N,np.int16); B=A.copy(); A[0]=1; B[1]=1
    return rec(A,B)

# options(i,j,...) uses a representative index of each point orbit.
# Within-block transpose atoms occur once. Across blocks their transpose
# is in the other block, so retain every forward orbital.
opts=[options(1,1,14),options(1,37,21),options(37,37,24)]
print("G2(2) order; block-adjacency choices:",pg(K).order(),list(map(len,opts)),flush=True)
for A,B,C in product(*opts):
    D=root|A|B|C
    if not (D.sum(axis=1)==36).all(): continue
    E=D.astype(np.int16)@D.astype(np.int16)
    if not ((E[D]==14).all() and (E[~D&~np.eye(N,dtype=bool)]==12).all()): continue
    p=rooted_iso(D)
    if p is None: continue
    if pg(K+[p]).order()==1209600: break
else: raise AssertionError("Hall-Janko extension not found")
Aut=small(K+[p],1209600)
K0=small((bytes(t.array_form) for t in pg(K).derived_subgroup().generators),6048)
J=small(K0+[conjugator(p)(q) for q in K0],604800)
groups=[("J2",604800,J),("J2:2",1209600,Aut)]
print("Reconstructed srg(100,36,14,12), group orders:",pg(J).order(),pg(Aut).order(),flush=True)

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
            U=[None]*n; U[0]=unit; order=[0]
            for i in order:
                for t,w in zip(gg,q):
                    j=w[i]
                    if U[j] is None: U[j]=mul(t,U[i]); order.append(j)
            assert len(order)==n and G%n==0
            def schreier():
                for i in order:
                    for t,w in zip(gg,q):
                        j=w[i]; z=mul(t,U[i])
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
        screen(((i,j) for i in range(N) for j in range(N) if i!=j and
                (directed or i<j) and D[i,j]==adj),
               tuple_action if directed else set_action,("pair",directed,adj))
# All involution classes meeting the root stabilizer, not random words.
local={bytes(t) for t in pg(K).generate_schreier_sims(af=True)}
local={v for v in local if v!=unit and mul(v,v)==unit}
while local:
    v=min(local)
    local-=orbit(v,[conjugator(t) for t in K])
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
    print("315-class triples {a,b,ab} within class:",len(lines),flush=True)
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
