```python
from itertools import combinations as C, permutations, product
from collections import Counter
from math import prod
from tempfile import NamedTemporaryFile
import numpy as np

def cross(a,b):
    return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3))
def det(a,b,c):
    return sum(x*y for x,y in zip(cross(a,b),c))
def sign(x):
    return (x>0)-(x<0)
def mask(I):
    return sum(1<<int(i) for i in I)
def sub(s):
    a=s
    while True:
        yield a
        if not a: break
        a=(a-1)&s

# A1,A2,A3,B1,B2,B3,X12,X13,X23. The last three are the
# intersections of the respective cross-joins, before relaxation.
A=[(x,0,1) for x in (0,2,7)]
B=[(x,1,1) for x in (1,5,16)]
X=[cross(cross(A[i],B[j]),cross(A[j],B[i])) for i,j in C(range(3),2)]
X=[tuple(sign(p[2])*x for x in p) for p in X]
pts=A+B+X
T=list(C(range(9),3))
base={t:sign(det(*(pts[i] for i in t))) for t in T}
expected={(0,1,2),(3,4,5),(6,7,8)}
for k,(i,j) in enumerate(C(range(3),2),6):
    expected.update([(i,j+3,k),(j,i+3,k)])
assert {t for t in T if not base[t]}==expected
base[6,7,8]=1
def chi(i,j,k):
    if len({i,j,k})<3: return 0
    return (-1)**((i>j)+(i>k)+(j>k))*base[tuple(sorted((i,j,k)))]
for i in range(9):
    for a,b,c,d in C([j for j in range(9) if i!=j],4):
        v=[chi(i,a,b)*chi(i,c,d),-chi(i,a,c)*chi(i,b,d),chi(i,a,d)*chi(i,b,c)]
        assert not any(v) or min(v)<0<max(v)
print("seed chi, increasing triples:",''.join("0+-"[base[t]] for t in T))

# Choose cocircuit C_L = chi(a,b,-) at the lexicographically first
# generating pair of each line; number lines by that pair.
lines=[]; coc=[]; pair={}
for a,b in C(range(9),2):
    row=tuple(chi(a,b,k) for k in range(9))
    L=tuple(k for k in range(9) if row[k]==0)
    if L not in lines:
        lines.append(L); coc.append(row)
    u=lines.index(L)
    k=next(k for k in range(9) if k not in L)
    pair[a,b]=(u,row[k]*coc[u][k])
assert len(lines)==20

# Exactly the open sectors of each rank-two contraction: a displacement
# from either ray along either side fills its one remaining zero.
constraints=[]
for i in range(9):
    ids=[u for u,L in enumerate(lines) if i in L]
    words=set()
    for a,b in permutations(range(9),2):
        if not chi(i,a,b): continue
        for e,f in product((1,-1),repeat=2):
            words.add(mask(u for u in ids if (e*coc[u][a] or f*coc[u][b])>0))
    assert len(words)==2*len(ids)
    constraints.append((mask(ids),words))
used=0; sols={0}
while constraints:
    j=max(range(len(constraints)),key=lambda j: ((constraints[j][0]&used).bit_count(),
                                                  constraints[j][0].bit_count()))
    scope,words=constraints.pop(j)
    overlap=scope&used
    groups={}
    for w in words: groups.setdefault(w&overlap,[]).append(w)
    sols={s|w for s in sols for w in groups.get(s&overlap,())}
    used|=scope
assert used==2**20-1
lex=set()
for a,b,c in permutations(range(9),3):
    if not chi(a,b,c): continue
    for e,f,h in product((1,-1),repeat=3):
        lex.add(mask(u for u,y in enumerate(coc) if (e*y[a] or f*y[b] or h*y[c])>0))
assert lex<=sols and all((used^s) in sols for s in sols)
print("line order:",lines)
print("generic localizations:",len(sols),"lex:",len(lex),"nonlex:",len(sols-lex),flush=True)

# Ranks and the two invariants in (2), computed by the subset
# expansion of the characteristic polynomial, on the actual D* minors.
cl=[0,1,2,3,4,5,6,7,8,0,0,1]
n=len(cl); U=(1<<n)-1
classes=[0]*(U+1)
for s in range(1,U+1):
    bit=s&-s
    classes[s]=classes[s^bit]|(1<<cl[bit.bit_length()-1])
bases=[t for t in T if base[t]]
bm=[mask(t) for t in bases]
rs=[min(2,s.bit_count())+int(any(s&b==b for b in bm)) for s in range(512)]
rD=[rs[c] for c in classes]
r0=[s.bit_count()+rD[U^s]-3 for s in range(U+1)]
ex=Counter(); flatdata=[]
for K in range(U):
    r=r0[K]
    if any(r0[K|1<<i]==r for i in range(n) if not K>>i&1): continue
    if any(r0[K^1<<i]<r for i in range(n) if K>>i&1): continue
    s=r0[U]-r
    beta=(-1)**(s-1)*sum((-1)**a.bit_count()*(r0[U]-r0[K|a]) for a in sub(U^K))
    b=K.bit_count()-r
    mu=(-1)**b*sum((-1)**a.bit_count() for a in sub(K)
                    if a.bit_count()+r0[K^a]-r==b)
    flatdata.append((hex(K),beta,mu))
    if beta*mu: ex[(U^K).bit_count()]+=beta*mu
rhs=prod(((4**k-1)//3)**e for k,e in ex.items())
pmod=1000003
print("proper cyclic flats (K,beta,mu):",flatdata)
print("RHS exponents:",sorted(ex.items()),"RHS at 2 mod p:",rhs%pmod)

# Dual cocircuits at infinity are the circuits of D. Parallel-pair
# circuits force bounded-tope signs to be constant on each class.
oldcir=[]
for t in T:
    if base[t]: continue
    w=next(w for w in range(9) if chi(t[0],t[1],w))
    vals=[(-1)**j*chi(*(t[:j]+t[j+1:]),w) for j in range(3)]
    oldcir.append((mask(t),mask(i for i,v in zip(t,vals) if v>0)))
for t in C(range(9),4):
    vals=[(-1)**j*base[t[:j]+t[j+1:]] for j in range(4)]
    if all(vals):
        oldcir.append((mask(t),mask(i for i,v in zip(t,vals) if v>0)))
clean=np.array([v for v in range(512)
                if all((v&s) not in (a,s^a) for s,a in oldcir)],dtype=np.int64)
tm=np.array(bm)
restr=clean[:,None]&tm
# The feasible dual vertices are the signed circuits (a,b,c,g)
# with a,b,c a basis of D. Their zero sets must be dual-independent.
expanded=[s for s in range(U+1) if s.bit_count()==3 and rD[s]==3]
for s in expanded:
    z=U^s
    # r_{(D+g)*}(z) = |z|-3+r_{D+g}({a,b,c,g})
    assert z.bit_count()-3+min(3,1+rD[s])==z.bit_count()==9
assert all(rD[U^mask(t)]==3 for t in C(range(n),2))  # dual simple, also after adding g
idx=[]; fac=[]; coords=[]
for a,b,c in bases:
    z=[pair[b,c],pair[a,c],pair[a,b]]
    idx.append([v[0] for v in z])
    fac.append([v[1]*e*base[a,b,c] for v,e in zip(z,(-1,1,-1))])
    coords.append([1<<a,1<<b,1<<c])
idx=np.array(idx); fac=np.array(fac); coords=np.array(coords)
m=[cl.count(i) for i in range(9)]
dist=np.array([sum(m[i] for i in range(9) if s>>i&1) for s in range(512)])
power=np.array([(-2)**int(d) for d in dist])
# T is the nonzero finite support of a face. Its dimension is |T|-3.
# For exact class support c, summing 3^(|T|-3) over copy choices
# yields prod(4^m_i-1)/27 whenever c contains an incident basis.
weights=np.array([prod(4**m[i]-1 for i in range(9) if s>>i&1)//27
                  if s.bit_count()>=3 else 0 for s in range(512)])
def detmod(a):
    a=a.copy()%pmod; d=1
    for j in range(len(a)):
        piv=next((k for k in range(j,len(a)) if a[k,j]),None)
        if piv is None: return 0
        if piv!=j:
            a[[j,piv]]=a[[piv,j]]; d=-d
        x=int(a[j,j]); d=d*x%pmod
        if j+1<len(a):
            f=a[j+1:,j]*pow(x,-1,pmod)%pmod
            a[j+1:,j+1:]=(a[j+1:,j+1:]-f[:,None]*a[j,j+1:])%pmod
    return d
def bareiss(a):
    a=[[int(x) for x in row] for row in a]; last=sg=1
    for j in range(len(a)-1):
        k=next((k for k in range(j,len(a)) if a[k][j]),None)
        if k is None: return 0
        if k!=j: a[k],a[j]=a[j],a[k]; sg=-sg
        x=a[j][j]
        for k in range(j+1,len(a)):
            y=a[k][j]
            for l in range(j+1,len(a)):
                a[k][l]=(x*a[k][l]-y*a[j][l])//last
        last=x
    return sg*a[-1][-1]

# Keep one representative under g -> -g, which negates all bounded
# signs and preserves separation and every face dimension.
reps=sorted((s for s in sols if s<(s^used)),key=lambda s:(s in lex,s))
saved=[]; traces=[]; examples=[]; mismatch=None
for s in reps:
    pos=(((((s>>idx)&1)*2-1)*fac>0)*coords).sum(axis=1)
    hits=(restr==pos)
    keep=np.bitwise_or.reduce(np.where(hits,tm,0),axis=1)==511
    Btop=clean[keep]; hits=hits[keep]
    assert len(Btop)==20
    # Every feasible face contains a vertex. Independence of its zero
    # set allows every subset of those zeros to be filled toward Btop.
    ok=np.zeros((20,512),dtype=bool)
    ok[:,tm]=hits
    for i in range(9):
        x=ok.reshape(-1,2,1<<i); x[:,1]|=x[:,0]
    z=ok*weights
    for i in range(9):
        x=z.reshape(-1,2,1<<i); x[:,1]+=x[:,0]
    sep=Btop[:,None]^Btop
    mat=z[np.arange(20)[:,None],511^sep]*power[sep]
    assert np.array_equal(mat,mat.T)
    d=detmod(mat)
    if d!=rhs%pmod:
        mismatch=(s,d,bareiss(mat),Btop.tolist(),mat.tolist())
        break
    if not examples or (s in lex and not examples[-1][1]):
        exact=bareiss(mat)
        assert exact==rhs
        examples.append((hex(s),s in lex,int(mat.trace()),exact))
    traces.append(int(mat.trace()))
    saved.append((Btop.copy(),np.packbits(hits,axis=1)))
print("expanded feasible vertices per localization:",len(expanded),
      "bounded topes:",20,"infinity-circuit-free class signings:",len(clean))
print("screened representatives:",len(traces),"mismatch:",mismatch)
if traces:
    print("S2 traces: min/max/distinct:",min(traces),max(traces),len(set(traces)))
print("integer determinant examples (mask,lex,trace,det):",examples)
if saved and mismatch is None:
    with NamedTemporaryFile(prefix="nonpappus_faces_",suffix=".npz",delete=False) as f:
        np.savez_compressed(f,top=np.array([x[0] for x in saved]),
                            hits=np.array([x[1] for x in saved]),tm=tm,m=m,
                            masks=reps,ex=sorted(ex.items()))
        print("face data for polynomial certification:",f.name,flush=True)
```
