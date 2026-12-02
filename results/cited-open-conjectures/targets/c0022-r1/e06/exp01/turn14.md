```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
import numpy as np
import sympy as sp
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
from sympy.combinatorics import Permutation, PermutationGroup

# Close the rank-13 gap for the triple cover of M22: any rank-6..12
# fusion of this action can only use a union of these 13 orbitals.
# Also screen the actions on orbits of lifted configuration stabilizers.
def perm(*cc):
    p=list(range(24))
    for c in cc:
        for i,j in zip(c,c[1:]+c[:1]): p[i-1]=j-1
    return tuple(p)
def mul(p,q): return tuple(p[j] for j in q)
def inv(p): return tuple(p.index(j) for j in range(len(p)))
def pg(gs): return PermutationGroup([Permutation(list(p)) for p in gs])
def small(stream,target):
    if target==1: return ()
    out=[]; G=None
    for p in stream:
        t=Permutation(list(p))
        if t.is_identity or (G is not None and G.contains(t)): continue
        out.append(tuple(p)); G=pg(out)
        assert target%G.order()==0
        if G.order()==target: return tuple(out)
    raise AssertionError(("incomplete generators",target))
g=perm(list(range(1,24)))
h=perm([3,17,10,7,9],[4,13,14,19,5],[8,18,11,12,23],[15,20,22,21,16])
z=perm([1,24],[2,23],[3,12],[4,16],[5,18],[6,10],[7,20],[8,14],
       [9,21],[11,17],[13,22],[15,19])
J=pg([g,h]).stabilizer(22)
m22=small((p.array_form for p in J.generators),443520)
outer=mul(inv(g),mul(z,g))
m22a=small(m22+(outer,),887040)

code=[0]
for j in range(12): code += [w^(0xc75<<j) for w in code]
code=[w|((w.bit_count()&1)<<23) for w in code]
X=sorted(w for w in code if w.bit_count()==8 and w<1<<22)
assert len(X)==330
idx={w:i for i,w in enumerate(X)}
N=[[j for j,v in enumerate(X) if not w&v] for w in X]
par=[-1]*330; par[0]=0; Q=[0]
for i in Q:
    for j in N[i]:
        if par[j]<0: par[j]=i; Q.append(j)
edges=[(i,j) for i in range(330) for j in N[i] if i<j]
chords=[ij for ij in edges if par[ij[0]]!=ij[1] and par[ij[1]]!=ij[0]]
plus=int("19004c1028106050002e10032814800d402c00420d8040066050018018304488108988c048c644611063c08448cc038612208c460411941490430a3131804a0c9041e146048c48852940c306288916801451452a20430628018926288030a288920892452a80145",16)
minus=int("236202005400a8417000830816020003640f014600020c00108000d844b01446246101016180898c4101b12312118318c9010b169404148619844828c350092282c0c10c1123462041b1850c1468830a2888a1450a8014502628892428014524906248a1430a18",16)
assert len(chords)==826 and not plus&minus and (plus|minus).bit_length()<=826
vol=np.zeros((330,330),np.int8)
for k,(i,j) in enumerate(chords):
    vol[i,j]=((plus>>k)&1)-((minus>>k)&1)
    vol[j,i]=-vol[i,j]
e=np.arange(990,dtype=np.int32)
deck=3*(e//3)+(e+1)%3
def maskmove(p,w): return sum(1<<p[j] for j in range(22) if w>>j&1)
@lru_cache(None)
def lift(p):
    v=np.array([idx[maskmove(p,w)] for w in X])
    for eps in (1,2):
        f=np.zeros(330,int)
        for j in Q[1:]:
            i=par[j]
            f[j]=(f[i]+int(vol[v[i],v[j]])-eps*int(vol[i,j]))%3
        if all((f[j]-f[i]-int(vol[v[i],v[j]])+eps*int(vol[i,j]))%3==0
               for i,j in edges):
            return (3*v[e//3]+(eps*e+f[e//3])%3).astype(np.int32)
    raise AssertionError("voltage lift failed")

def configs(gs,order,obj):
    ident=tuple(range(24))
    U={obj:ident}; bfs=[obj]
    for w in bfs:
        for p in gs:
            v=maskmove(p,w)
            if v not in U: U[v]=mul(p,U[w]); bfs.append(v)
    def schreier():
        for w in bfs:
            for p in gs:
                v=maskmove(p,w); z=mul(p,U[w])
                if z!=U[v]: yield mul(inv(U[v]),z)
    assert order%len(bfs)==0
    return small(schreier(),order//len(bfs)),order//len(bfs),set(bfs)

def components(pp,n):
    if not pp: return np.arange(n)
    v=np.stack(pp,axis=1).astype(np.int32)
    ptr=np.arange(0,v.size+1,v.shape[1],dtype=np.int32)
    return connected_components(csr_matrix((np.ones(v.size,np.int8),v.ravel(),ptr),
                                           shape=(n,n)),directed=True,
                                connection="strong")[1]
def layers(T):
    L=np.full(len(T),-1,int); L[0]=d=0; front=L==0
    while True:
        front=T[front].any(axis=0)&(L<0)
        if not front.any(): return L,d
        d+=1; L[front]=d
def partitions(S):
    if not S:
        yield ()
        return
    a,*tail=S
    for R in partitions(tail):
        yield ((a,),)+R
        for j,B in enumerate(R): yield R[:j]+((a,)+B,)+R[j+1:]
def containing_fusions(P,tr,L):
    # A scheme containing this graph must refine its distance partition:
    # distance matrices are Boolean combinations of supports of powers.
    la=[tuple(np.flatnonzero(L==i).tolist()) for i in range(int(max(L))+1)]
    parts=[()]
    for S in la: parts=[Y+R for Y in parts for R in partitions(S)]
    out=Counter()
    for B in parts:
        tag={i:t for t,b in enumerate(B) for i in b}
        if any(len({tag[tr[i]] for i in b})!=1 for b in B): continue
        good=True
        for A in B:
            T=P[list(A)].sum(axis=0)
            M=np.stack([T[:,C].sum(axis=1) for C in B],axis=1)
            if any(not (M[list(C)]==M[C[0]]).all() for C in B):
                good=False; break
        if not good: continue
        metric=False
        for A in B[1:]:
            if tag[tr[A[0]]]!=tag[A[0]]: continue
            l,d=layers(P[list(A)].sum(axis=0))
            if min(l)>=0 and d==len(B)-1: metric=True; break
        out[len(B),"metric" if metric else "nonmetric"]+=1
    return out

total=Counter()
ranks=Counter()
sources=defaultdict(list)
def screen(gs,ordH,tag,full=False):
    pp=[deck]+[lift(p) for p in gs]
    orb=components(pp,990)
    for o in np.unique(orb):
        ids=np.flatnonzero(orb==o)
        n=len(ids)
        if n<6 or (not full and n*n>36*ordH): continue
        q=[np.searchsorted(ids,p[ids]).astype(np.int32) for p in pp]
        raw=components([(n*p[:,None]+p).ravel() for p in q],n*n).reshape(n,n)
        rr=np.sort(np.unique(raw[0],return_index=True)[1]); r=len(rr)
        assert r==raw.max()+1
        ranks[r]+=1
        if not (6<=r<=12 or (full and r==13)): continue
        lut=np.empty(r,np.int16); lut[raw[0,rr]]=np.arange(r)
        lab=lut[raw]; row=lab[0]; tr=lab[rr,0]
        assert np.array_equal(tr[tr],np.arange(r)) and rr[0]==0
        P=np.empty((r,r,r),np.int32)
        for i,j in enumerate(rr):
            P[:,i,:]=np.bincount(r*lab[j]+row,minlength=r*r).reshape(r,r)
        C=Counter()
        metric=any(tr[i]==i and layers(T)[1]==r-1 for i,T in enumerate(P[1:],1))
        C["metric" if metric else "nonmetric"]+=1
        bound=r-1 if full and r==13 else r-5
        unions=[()]
        for i in range(1,r):
            if tr[i]<i: continue
            atom=tuple(sorted({i,int(tr[i])}))
            unions += [U+atom for U in unions if len(U)+len(atom)<=bound]
        for I in unions[1:]:
            C["unions"]+=1
            T=P[list(I)].sum(axis=0); L,d=layers(T)
            if min(L)<0: C["disconnected"]+=1; continue
            if d<5: C["short"]+=1; continue
            M=np.stack([T[:,L==j].sum(axis=1) for j in range(d+1)],axis=1)
            B=[M[L==j][0] for j in range(d+1)]
            if any(not (M[L==j]==B[j]).all() for j in range(d+1)):
                C["nonDR"]+=1; continue
            b=tuple(int(B[j][j+1]) for j in range(d))
            c=tuple(int(B[j][j-1]) for j in range(1,d+1))
            C["DR"]+=1
            source=(tag,n,r,int(ids[0]),tuple(ids[rr[list(I)]].tolist()))
            sources[b,c].append(source)
            if full and r==13:
                print("All intermediate fusion schemes containing survivor:",
                      source,dict(containing_fusions(P,tr,L)),flush=True)
        total.update(C)
        print(tag,"orbit base/degree/rank",ids[0],n,r,"screen",dict(C),flush=True)

for name,gs,ordH in (("M22",m22,443520),("M22:2",m22a,887040)):
    screen(gs,ordH,(name,"full"),True)
    # All stabilizers, up to conjugacy, of coordinate subsets of sizes 1..4
    # and of intersections of Steiner octads/dodecads with the 22 coordinates.
    sets={sum(1<<i for i in c) for k in range(1,5)
          for c in combinations(range(22),k)}
    sets.update(w%2**22 for w in code if w.bit_count() in (8,12))
    count=0
    while sets:
        w=min(sets)
        h,order,orbit=configs(gs,ordH,w)
        sets-=orbit
        screen(h,order,(name,"setwise",hex(w),order))
        count+=1
    print(name,"configuration stabilizer classes by mask orbit",count,flush=True)

def cert(b,c):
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
print("Totals:",dict(total),"rank histogram:",sorted(ranks.items()))
for (b,c),ids in sources.items():
    print("array",b,c,"number",len(ids),"first source",ids[0],"certificate",cert(b,c))
```
