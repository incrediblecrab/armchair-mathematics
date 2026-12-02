```python
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd, isqrt
from time import monotonic
import numpy as np
import sympy as sp
from sympy.combinatorics import Permutation, PermutationGroup
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components

# Reconstruct two additional sporadic coset-action sources: HS and HS:2.
# Their natural 100-point action alone has insufficient rank. Use stabilizers
# of configurations and centralizers of involutions instead.
start = monotonic()
def tab(p): return bytes.maketrans(bytes(range(len(p))), p)
def mul(p,q): return q.translate(tab(p))
def inv(p): return bytes(range(len(p))).translate(bytes.maketrans(p,bytes(range(len(p)))))
def PG(gs): return PermutationGroup([Permutation(list(p)) for p in gs])
def small(gs,target):
    h, H = [], None
    for p in gs:
        t = Permutation(list(p))
        if t.is_identity or (H is not None and H.contains(t)): continue
        h.append(p)
        H = PG(h)
        o = H.order()
        assert target%o==0
        if o==target: return h
    if target==1: return []
    raise AssertionError(("insufficient generators",target))
def perm(*cc):
    p = list(range(24))
    for c in cc:
        for i,j in zip(c,c[1:]+c[:1]): p[i-1]=j-1
    return bytes(p)
g=perm(list(range(1,24)))
h=perm([3,17,10,7,9],[4,13,14,19,5],[8,18,11,12,23],[15,20,22,21,16])
z=perm([1,24],[2,23],[3,12],[4,16],[5,18],[6,10],[7,20],[8,14],
       [9,21],[11,17],[13,22],[15,19])
def bits(w):
    while w:
        t=w&-w
        yield t.bit_length()-1
        w-=t
code=[0]
for j in range(12): code += [w^(0xc75<<j) for w in code]
octads=[w|((w.bit_count()&1)<<23) for w in code if w.bit_count() in (7,8)]
blocks=sorted(w&((1<<22)-1) for w in octads if w>>22==3)
assert len(blocks)==77 and all(w.bit_count()==6 for w in blocks)
index={w:i+23 for i,w in enumerate(blocks)}
N=[set() for _ in range(100)]
def edge(i,j):
    N[i].add(j); N[j].add(i)
for j in range(1,23): edge(0,j)
for w in blocks:
    i=index[w]
    for j in bits(w): edge(i,1+j)
    for v in blocks:
        if v<w and not v&w: edge(i,index[v])
assert all(len(Y)==22 for Y in N)
assert all(len(N[i]&N[j])==(0 if j in N[i] else 6)
           for i,j in combinations(range(100),2))
def induced(p):
    assert set(p[:22])==set(range(22))
    return bytes([0]+[1+j for j in p[:22]]+
                 [index[sum(1<<p[j] for j in bits(w))] for w in blocks])
M=PG([g,h]).stabilizer(22)
m22=small((induced(bytes(v.array_form)) for v in M.generators),443520)
outer=induced(mul(inv(g),mul(z,g)))
assert PG(m22+[outer]).order()==887040

# Construct a root-moving automorphism by paired equitable refinement.
e=bytes(range(100))
def automorphism(A,B):
    while True:
        ids={}
        def refine(c):
            ans=[]
            for i,nb in enumerate(N):
                sig=(c[i],tuple(sorted(c[j] for j in nb)))
                ans.append(ids.setdefault(sig,len(ids)))
            return ans
        a,b=refine(A),refine(B)
        counts=Counter(a)
        if counts!=Counter(b): return None
        old=len(set(A))
        A,B=a,b
        if len(counts)==old: break
    if len(counts)==100:
        p=bytes(B.index(v) for v in A)
        return p if all({p[j] for j in N[i]}==N[p[i]] for i in e) else None
    color=min((v for v in counts if counts[v]>1),key=lambda v:(counts[v],v))
    x=A.index(color)
    aa=A.copy(); aa[x]=100
    for y in e:
        if B[y]!=color: continue
        bb=B.copy(); bb[y]=100
        p=automorphism(aa,bb)
        if p is not None: return p
A=[0]*100; B=A.copy()
A[0]=1; B[1]=1
p=automorphism(A,B)
assert p is not None and p[0]==1
hs=small(m22+[mul(p,mul(q,inv(p))) for q in m22],44352000)
aut=small(hs+[outer],88704000)
groups=[("HS",44352000,hs),("HS:2",88704000,aut)]
print("Verified orders HS, HS:2:",PG(hs).order(),PG(aut).order(),
      "generators",len(hs),len(aut),flush=True)

def components(maps,n):
    if not maps: return np.arange(n)
    v=np.stack(maps,axis=1).astype(np.int32)
    ptr=np.arange(0,v.size+1,v.shape[1],dtype=np.int32)
    return connected_components(csr_matrix((np.ones(v.size,np.int8),v.ravel(),ptr),
                                           shape=(n,n)),directed=False)[1]
def move(q,kind):
    if kind=="set": return lambda t: tuple(sorted(q[i] for i in t))
    if kind=="tuple": return lambda t: tuple(q[i] for i in t)
    qi,T=inv(q),tab(q)
    return lambda t: qi.translate(tab(t.translate(T)))
def images(f,X,idx):
    return np.fromiter((idx[f(x)] for x in X),np.int32,count=len(X))

stats=defaultdict(Counter)
ranks=defaultdict(Counter)
misses=[]
answers=defaultdict(list)
def layers(T):
    r=len(T); L=np.full(r,-1,int)
    L[0]=d=0
    front=L==0
    while True:
        front=T[front].any(axis=0)&(L<0)
        if not front.any(): return L,d
        d+=1; L[front]=d
def screen(Y,kind,tag):
    Y=sorted(set(Y))
    idx={x:i for i,x in enumerate(Y)}
    image_cache={}
    for name,G,gg in groups:
        for t in gg:
            if t not in image_cache: image_cache[t]=images(move(t,kind),Y,idx)
        qq=[image_cache[t] for t in gg]
        labels=components(qq,len(Y))
        for orb in np.unique(labels):
            pos=np.flatnonzero(labels==orb)
            n=len(pos)
            if n<6 or n*n>12*G: continue
            X=[Y[j] for j in pos]
            index={x:i for i,x in enumerate(X)}
            q=[np.searchsorted(pos,v[pos]) for v in qq]
            target=G//n
            assert target*n==G
            U=[None]*n
            U[0]=e; order=[0]
            tg=[tab(t) for t in gg]
            for i in order:
                for t,v in zip(tg,q):
                    j=v[i]
                    if U[j] is None: U[j]=U[i].translate(t); order.append(j)
            assert len(order)==n
            def schreier():
                for i in order:
                    for t,v in zip(tg,q):
                        j=v[i]; w=U[i].translate(t)
                        if w!=U[j]: yield mul(inv(U[j]),w)
            stab=small(schreier(),target)
            lab=components([images(move(t,kind),X,index) for t in stab],n)
            _,first,row=np.unique(lab,return_index=True,return_inverse=True)
            ordidx=np.argsort(first); rr=first[ordidx]; row=np.argsort(ordidx)[row]
            r=len(rr); ranks[name][r]+=1
            if not 6<=r<=12: continue
            C=stats[name]
            C["actions"]+=1
            tr=[]
            P=np.empty((r,r,r),np.int32)
            for a,j in enumerate(rr):
                t=U[j]
                assert move(t,kind)(X[0])==X[j]
                tr.append(int(row[index[move(inv(t),kind)(X[0])]]))
                dest=row[images(move(t,kind),X,index)]
                P[:,a,:]=np.bincount(r*row+dest,minlength=r*r).reshape(r,r)
            assert all(tr[tr[i]]==i for i in range(r))
            if any(tr[i]==i and layers(P[i])[1]==r-1 for i in range(1,r)):
                C["metric"]+=1
                continue
            C["nonmetric"]+=1
            atoms=[tuple(sorted({i,tr[i]})) for i in range(1,r) if i<=tr[i]]
            unions=[()]
            for a in atoms: unions += [I+a for I in unions if len(I)+len(a)<=r-5]
            for I in unions[1:]:
                C["unions"]+=1
                T=P[list(I)].sum(axis=0)
                L,d=layers(T)
                if (L<0).any(): C["disconnected"]+=1; continue
                if d<5: C["short"]+=1; continue
                M=np.stack([T[:,L==j].sum(axis=1) for j in range(d+1)],axis=1)
                Q=[M[L==j][0] for j in range(d+1)]
                bad=next((j for j in range(d+1) if not (M[L==j]==Q[j]).all()),None)
                if bad is not None:
                    C["nonDR"]+=1
                    if len(misses)<5:
                        v=np.unique(M[L==bad],axis=0)
                        misses.append((name,tag,n,r,I,d,bad,v[:,max(0,bad-1):bad+2].tolist()))
                    continue
                b=tuple(int(Q[j][j+1]) for j in range(d))
                c=tuple(int(Q[j][j-1]) for j in range(1,d+1))
                C["DR"]+=1
                answers[b,c].append((name,tag,n,r,X[0],tuple(X[rr[i]] for i in I)))
    print("Completed",tag,"cumulative statistics",{n:dict(s) for n,s in stats.items()},flush=True)

for kind in ("set","tuple"):
    for adjacent in (True,False):
        screen(((i,j) for i in e for j in e if i!=j and (kind=="tuple" or i<j)
                and (j in N[i])==adjacent),kind,(kind,"pair",adjacent))
screen(combinations(e,3),"set","unordered triples")
nonedges=[(i,j) for i,j in combinations(e,2) if j not in N[i]]
screen((tuple(sorted((i,j,a,b))) for i,j in nonedges
        for a,b in combinations(N[i]&N[j],2)),"set","quadrangles")
screen((tuple(sorted(N[i]&N[j])) for i,j in nonedges),"set","common-neighbor hexads")

# Additional actual cosets: conjugacy classes of involutions obtained as
# powers of short words, including outer involutions. No assertion that this
# part produces every class. A discarded orbit exceeds both degree bounds.
def involution(t):
    m=1
    seen=set()
    for i in e:
        if i in seen: continue
        j=i; k=0
        while j not in seen:
            seen.add(j); j=t[j]; k+=1
        m=m*k//gcd(m,k)
    if m%2: return None
    s=e
    for _ in range(m//2): s=mul(s,t)
    assert s!=e and mul(s,s)==e
    return s
seeds=set()
front={e}
for _ in range(3):
    front={mul(t,a) for t in aut for a in front}
    seeds.update(u for t in front if (u:=involution(t)) is not None)
moves=[move(t,"conjugacy") for t in aut]
cap=max(isqrt(12*88704000),2*isqrt(12*44352000))
done=set()
for v in sorted(seeds):
    if v in done: continue
    if monotonic()-start>210:
        print("Involution seeds time-limited",flush=True); break
    orb=[v]; used={v}
    for t in orb:
        for f in moves:
            w=f(t)
            if w not in used: used.add(w); orb.append(w)
        if len(used)>cap: break
    done.update(used & seeds)
    if len(used)<=cap:
        screen(used,"conjugacy",("involution class",len(used),v.hex()))
print("Ranks by group:",{n:sorted(v.items()) for n,v in ranks.items()})
print("HS screens:",{n:dict(s) for n,s in stats.items()},"distinct arrays",len(answers))
print("NonDR witnesses (group,action,n,rank,union,d,bad layer,neighbor triples):",misses)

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
    iso=chi.intervals(eps=sp.Rational(1,10**12))
    assert len(iso)==d+1 and all(m==1 for _,m in iso)
    box=iso[-2][0]
    def delta(i,j):
        p=i*i*(one-u[j])-j*j*(one-u[i])
        l,h=box
        if l==h: return p.eval(l)
        if p.is_zero or p.gcd(chi).count_roots(l,h): return 0
        while True:
            lo=hi=0
            for z in p.all_coeffs():
                v=lo*l,lo*h,hi*l,hi*h
                lo,hi=min(v)+z,max(v)+z
            if lo>0 or hi<0: return (lo,hi)
            l,h=chi.refine_root(l,h,eps=(h-l)/8)
    return (sp.factor(chi.as_expr()),box,
            [(i,delta(i,d-1),delta(i,d)) for i in range(d//2+1,d-1)],delta(d-1,d))
for (b,c),ids in answers.items():
    print("array",b,c,"number",len(ids),"first action/base/adjacency",ids[0],
          "exact endpoint certificate",certificate(b,c))
```
