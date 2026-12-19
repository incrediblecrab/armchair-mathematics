```python
from collections import defaultdict
from fractions import Fraction as Q
from itertools import permutations, product, combinations
from math import lcm
import base64, json, zlib
import numpy as np

blob = 'c-oDUTMES>3`95NhZD-BdlC1)jdFc8#?b~TSU8!UBuxn+#o#(Qha?^voxZ%;_{c`h)FzH>)W<=iTUYw$^G5ZavawGlCJ2YS!$jW6e9~wv%Qo|!tt)-+yv4d7XyIKVa&b&$LfeFCZwbFy_Ma8D%q<P`t%JB0>4ha6a>8ZYrKMjSmvVIbGSp$V$KHwhi(oBX)iJqD*$rQQMKoNuQ8sI3u&h+eMK;GVWH$Ev08{Jr&j'
reps = json.loads(zlib.decompress(base64.b85decode(blob)))
R = np.array(sorted(v for v in product((-1,0,1),repeat=4)
                    if sum(x!=0 for x in v) in (2,4)
                    and next(x for x in v if x)==1),dtype=int)
S = np.array([(1,)+z for z in product((-1,1),repeat=3)],dtype=int)
M = {}
for i,(den,w) in enumerate(reps):
    I=np.flatnonzero(w)
    M[i]=(den,R[I].T*np.asarray(w,dtype=int)[I])
    if i: assert max(abs(S@M[i][1]).sum(1))==den

# Tight-space certificates with no floating arithmetic or SDP for these
# five representatives. Keep Schur entries as Python integers throughout.
def small(rid):
    den,B=M[rid]
    n=4+B.shape[1]
    ix=range(1<<n)
    sig=1-2*((np.arange(1<<n)[:,None]>>np.arange(n))&1)
    d=list(map(int,den-((sig[:,:4]@B)*sig[:,4:]).sum(1)))
    tight=[x for x in ix if d[x]==0]
    h=defaultdict(list)
    rk=[0]*len(ix)
    L=840
    for i,j in zip(*np.nonzero(B)):
        a,b=1<<int(i),1<<(4+int(j))
        for v in ix:
            if v&(a|b): continue
            pairs=((v,v^a^b),(v^a,v^b))
            typ=[int(d[x]>0)+int(d[y]>0) for x,y in pairs]
            pref=[(d[x]+d[y])*(o==max(typ)) for (x,y),o in zip(pairs,typ)]
            f=sum(pref)
            assert f>0
            k=(2*L*pref[0]+f)//(2*f)
            for (x,y),z in zip(pairs,(k,L-k)):
                if not z: continue
                z*=2*int(B[i,j])
                assert d[x]+d[y]>0
                if d[x] and d[y]:
                    rk[x]+=abs(z); rk[y]+=abs(z)
                else:
                    if d[x]: x,y=y,x
                    h[y].append((x,z))
    alpha=max(Q(k,L*g) for k,g in zip(rk,d) if g)
    K=lcm(*set(g for g in d if g))
    gram=defaultdict(int)
    for y,adj in h.items():
        assert len(set(x for x,z in adj))==len(adj)
        for i,(x,z) in enumerate(adj):
            for v,w in adj[i:]:
                gram[min(x,v),max(x,v)]+=z*w*(K//d[y])
    # On a product spinor every pair with the same base AND and XOR mask
    # has the same amplitude product. Average the coefficients over each
    # full tight face. Every other group's total is exactly zero here.
    gsum=defaultdict(int)
    rows={x:Q(gram[x,x]) for x in tight}
    for (x,y),z in gram.items():
        if x!=y: gsum[x&y,x^y]+=z
    groups=0
    for (base,mask),total in gsum.items():
        if not total: continue
        groups+=1
        div=1<<(mask.bit_count()-1)
        step=Q(abs(total),div)
        s=mask
        while True:
            x=base^s
            assert d[x]==0
            rows[x]+=step
            if s==0: break
            s=(s-1)&mask
    g=max(rows.values())/(K*L**2*den)
    # D-t K_LL/L >= (1-alpha*t)D; completing the square gives
    # F(t)/beta <= 1 + t² g/(1-alpha*t). The transferred Gram form is
    # evaluated on the FULL product amplitude, not a renormalized projection.
    coeff=g/(1-alpha/128)
    assert alpha<128 and coeff<Q(499,1000)
    print("id",rid,"alpha",alpha,"tight Gram row/beta",g,"nonzero face groups",groups,
          "uniform coefficient through 1/128",coeff,flush=True)

for rid in (16,18,21,24,26): small(rid)

# Translate the conditional certificates into signed injections of settings,
# checking their exact sums without an LP or a feasibility tolerance.
decs={
17:[(3,1,[0,1,0,0,1,0,0,-1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0]),
    (15,1,[1,0,1,1,0,1,-1,0,0,0,0,1,1,1,-1,0,0,1,-1,1,0,1,0,-1])],
19:[(3,2,[0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,-1]),
    (16,1,[1,1,0,1,1,0,-1,-1,0,1,1,2,1,1,0,-1,-1,2,-1,1,0,-1,1,0])],
20:[(3,1,[1,0,0,0,1,0,-1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0]),
    (15,1,[0,1,1,1,0,1,0,-1,0,0,0,1,0,1,-1,0,-1,1,0,1,0,-1,1,1]),
    (15,1,[0,1,1,1,0,1,0,-1,0,0,0,1,1,1,-1,0,0,1,-1,1,0,-1,0,1])],
22:[(3,1,[0,0,0,0,0,0,0,1,0,0,0,1,0,0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0]),
    (3,1,[0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,-1,0,0,1,0,0,0,0,0,0,0]),
    (15,1,[0,1,1,0,1,1,0,0,-1,-1,0,0,1,1,0,-1,1,0,0,0,0,0,1,1,0,-1,0,1])],
23:[(15,1,[0,0,1,1,1,0,1,0,0,-1,0,0,0,1,0,0,1,-1,0,-1,1,0,0,1,0,-1,1,1]),
    (15,1,[0,1,1,1,0,1,0,1,-1,-1,0,0,1,0,1,1,1,-1,0,0,0,0,-1,1,0,0,0,0])]
}

def injection(src,D):
    A=M[src][1]
    for p in permutations(range(4)):
        for s in S:
            C=A[list(p)]*s[:,None]
            taken=set()
            mov=[]
            for col in C.T:
                opts=[(j,e) for j in range(D.shape[1]) for e in (-1,1)
                      if j not in taken and np.array_equal(e*col,D[:,j])]
                if not opts: break
                j,e=opts[0]
                taken.add(j); mov.append(e*(j+1))
            if len(mov)==C.shape[1]:
                rec=np.zeros_like(D)
                for col,j in zip(C.T,mov): rec[:,abs(j)-1]=int(np.sign(j))*col
                if np.array_equal(rec,D):
                    return tuple((i+1)*int(e) for i,e in zip(p,s)),tuple(mov)
    raise AssertionError(("not a signed injection",src,D))

for rid,terms in decs.items():
    den,B=M[rid]
    rec=np.zeros_like(B); mass=0; cert=[]
    for src,c,vals in terms:
        A=np.array(vals).reshape(B.shape)
        ps,js=injection(src,A)
        mass+=c*M[src][0]; rec+=c*A
        cert.append((src,c,ps,js))
    assert mass==den and np.array_equal(rec,B)
    print("id",rid,"sum of integer matrices (source,multiplicity,signed rows,signed column destinations)",cert)

# Verify the other five nontrivial-size reductions, without optimization.
def atoms(m):
    for i,j in product(range(4),range(m)):
        a=np.zeros((4,m),dtype=int); a[i,j]=2
        yield a; yield -a
    for I,J in product(combinations(range(4),2),combinations(range(m),2)):
        for v in product((-1,1),repeat=4):
            if np.prod(v)!=-1: continue
            a=np.zeros((4,m),dtype=int)
            a[np.ix_(I,J)]=np.reshape(v,(2,2))
            yield a

cs={10:([(54,2),(111,2),(239,2)]),11:[(126,2),(182,2),(287,2)],
    12:[(51,2),(87,2),(110,2),(315,2)],13:[(26,2),(70,2),(111,2),(181,2)],
    14:[(54,4),(83,2),(111,2),(239,2)]}
for rid,terms in cs.items():
    den,B=M[rid]; aa=list(atoms(B.shape[1]))
    assert sum(c for j,c in terms)==den
    assert np.array_equal(sum(c*aa[j] for j,c in terms),2*B)
print("Direct small-tilt orbit cover:",
      {"entry/CHSH":sorted(cs),"elementary Schur":[16,18,21,24,26],
       "optimized exact Schur":[15,25],"signed injections":sorted(decs)})
assert set(cs)|set(decs)|{16,18,21,24,26,15,25}==set(range(10,27))
den,B=M[15]
s=S[np.argmax(abs(S@B).sum(1))]
b=np.where(s@B>=0,1,-1)
print("Equality witness integer B =",B.tolist(),"eight sign scores =",abs(S@B).sum(1).tolist(),
      "Alice signs",s.tolist(),"Bob signs",b.tolist(),"Frobenius squared",int(s@B@b)**2,
      "beta squared",den**2)
```
