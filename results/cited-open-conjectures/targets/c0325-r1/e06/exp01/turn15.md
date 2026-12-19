```python
from itertools import combinations as C
from collections import Counter, defaultdict
from functools import lru_cache
import json, zlib, time
import numpy as np

# Look for a common, small, certified GP obstruction among the 61 exact
# covers. Canonicalize the obstruction, not the cover: one certificate can
# then exclude many alternate owner assignments.
h = """
78da95586d726c2b08dc903f1415752d53d9ff361e1f8d3a9999dc79954aeae464b0a18106f3783c1ed412d1f8498fc1a9b4f9234f8f9e4a4ef21c2f134dfdbdda1f0ba5998a7ca4a552d3b2c7aaaf72
2a251535482355fb2e89524e5d9e9bfc2c897fec880fa002522a7f40d5bf1980c092c236b8d10d93e5b79ad8510cb126f5c33c9003c47e1d733dead5be8ba55a54f9d2e7b7f6d5ec3b18987a08236ac5
561bb7d413ea6deffeafcff6e29ad8a9659767beec376b65296b55e293673da8a9f1570436cb1047f8eac98ce8158d2cea613e2877641198ef9769907099aa8bea743587c793e90a38b777febb5a377d
a1a81eb5d74895df4ba056e0bd37ed865a8c282fb830dd64ad254f533eddc4d541f69ee5449a5ada5d4ecc725a159eb27355494898cbf9ea51d11449b71260548e462a7fb7a457d0d7d46d424a9d34fb
6cd96d22afbc2eb3e5968dbcbeebab26c0f608b87a69163bdee086f59481aa9d32b2e2a3404396bde4cc0406c652434ad1bc335ce38836eb3b4b683392bd0e37b1d6b84da0341f740463e6cfad6bf158
18851168432afbcebff75eb3e2e9bffb8ed13713c64ef1320aa3edc98cbd8ca3e93a400d7f1ed5dac80ce406fde027648a5c44937aed2b723792d87e9219373b2c7b15e8c74fe48edcc0f5327787f578
01cbae5961dcd31d39c37a397c47563d4964ad33eeda7f9ba27fc8eb2d8fdd998e5e2b15301130a15ff959dbde5b2fa3b4985985bc3d19ff8ddc90da613417d463ff0eb91b2a4127c6b3714193aedbd6
41ed044f6a507d66c293f13d10a683ce1881c5ccc8caeaadf127e40615664bb0d70afd76fb1372c7088b61f4c6f82ab01018286b35e40677436ff89db1d7f16decc5dc0c3ff2fcc1f815996247d8b2de
ed98af9087a1963d7b8eb17744292ab294db912b928920af9a50b5389a60c68c77d9a06bca5513da86428a96cfbb2e8ad7e37d42f39440a9fc4c06bd417286f0501cf0ba26d07141cf6bc86b0db13267
2e17e284751496cff4246c289e1e7dca20ad3e1f0053dab9f2c76e9b56c30076aa3338a0d713686f3a7e82e56ca5867da3a3403352a64178ca58dba1be0cead8416507aad346d95983743d92bc4acb2d
f940cdfed98200e8a84a83346bcc19e323c742b1c7e37c2ad7d8411aa4ac23097c6d687ff96c73af90af6f7f3acc1771d5d571f954ce97fa96e4bb842aba7bdaae9903bb6995e1c1354c46fe8a62b6b5
c957a5b5747f4ac4c27913d4c9d74e0e1c541981dc8a9a20c89fef3cc53796bd81ef3b037651da2a5050e05b323bb25810e4c47a55084daf41668c44931de846bdb889e54a3b39efde75d982dd591fff
6267d968adbe1d77674717c8def7b25d4e36668a65761864a8400c989c745ec3c16065a6589e07f6a18afb085bdedd685efb71dcc980d4f70ca858b3f909c9952a439c8014ba3f30b49b65727cc74a99
b667efa5fba664eb62868e44b475df98ca46744da17d0b88dbe53a7ac698b0ce63db0593bf4da1f848ccbe27c992a417527921a30b43c273388fc3153efb32e0b71e476473badc8d98cfd6cfce6c8342
0e44e773bdc15971421d334f79d9f5aeeaf7f89fda9191c975df95947928bcdf1e7c5c74ef90794273e7fdceb5e79236ae478afb0d12c95ea251b27957695cc804f3abe8fed54cf9b8e6b8213986e95d
11777e8a31d8d3e66293b04c42cb8e8ab1a1583b7defaacf9d5f6523b5744ac791cb919d79b67ef7d92bc227ef00add73f50e29f2a0b92ef423ab05b756bc89fff0009dd9cce
"""
buf=bytes.fromhex(h)
assert (len(buf),zlib.crc32(buf))==(1270,0xbbda14c4)
covers=json.loads(zlib.decompress(buf))
pc=int.bit_count
@lru_cache(None)
def bits(m):
    return tuple(i for i in range(m.bit_length()) if m>>i&1)
def mask(I):return sum(1<<i for i in I)
def extensions(n,L):
    taken={ij for m in L for ij in C(bits(m),2)}
    A=tuple(L)+tuple(mask(ij) for ij in C(range(n),2) if ij not in taken)
    def rec(j,m,T):
        yield tuple(sorted([x for x in L if x not in T]+[x|1<<n for x in T]))
        for z in range(j,len(A)):
            if not m&A[z]:yield from rec(z+1,m|A[z],T+(A[z],))
    yield from rec(0,0,())
def sig(n,L):
    I=[[] for _ in range(n)];M=[[0]*n for _ in range(n)]
    for m in L:
        T=bits(m)
        for i in T:
            I[i].append(T)
            for j in T:
                if i!=j:M[i][j]=m
    col=(0,)*n
    while True:
        s=tuple((col[i],tuple(sorted(tuple(sorted(col[j] for j in T)) for T in I[i]))) for i in range(n))
        D={a:k for k,a in enumerate(sorted(set(s)))};c=tuple(D[x] for x in s)
        if len(set(col))==len(D):return tuple(sorted(s)),(c,M)
        col=c
def iso(A,B):
    c,P=A;d,Q=B;n=len(c);J=[[j for j in range(n) if c[i]==d[j]] for i in range(n)]
    O=sorted(range(n),key=lambda i:(len(J[i]),-sum(map(bool,P[i]))));f=[-1]*n
    def rec(k,m):
        if k==n:return tuple(f)
        i=O[k]
        for j in J[i]:
            if m>>j&1:continue
            for z,h in enumerate(O[:k]):
                a=P[i][h];b=Q[j][f[h]]
                if pc(a)!=pc(b) or (a and any(((a>>q)^(b>>f[q]))&1 for q in O[:z])):break
            else:
                f[i]=j
                if (im:=rec(k+1,m|1<<j)) is not None:return im
        return None
    return rec(0,0)
def unique(n,src):
    G=defaultdict(list)
    for L in src:
        k,A=sig(n,L)
        if not any(iso(A,B) is not None for B in G[k]):
            G[k].append(A);yield L

@lru_cache(None)
def relations(n):
    E=range(n);ix={t:i+1 for i,t in enumerate(C(E,3))}
    def det(q,i,j):
        return (1<<ix[tuple(sorted((q,i,j)))]) | (((q>i)+(q>j)+(i>j))%2)
    GP=[]
    for q in E:
        for a,b,c,d in C([i for i in E if i!=q],4):
            GP.append((det(q,a,b)^det(q,c,d),1^det(q,a,c)^det(q,b,d),det(q,a,d)^det(q,b,c)))
    return ix,GP

def obstruction(n,L):
    ix,GP=relations(n)
    Z=sum(1<<ix[t] for m in L for t in C(bits(m),3))
    D={};source=[];full=[]
    def reduce(x):
        v=0
        while x>1:
            j=x.bit_length()-1
            if j not in D:break
            r,t=D[j];x^=r;v^=t
        return x,v
    for gi,T in enumerate(GP):
        U=[u for u in T if not u&Z]
        assert len(U)!=1
        if len(U)==3:full.append(gi)
        if len(U)!=2:continue
        row=U[0]^U[1]^1
        r,t=reduce(row)
        if r==1:return ("parity",[source[i] for i in bits(t)]+[gi])
        if r:
            D[r.bit_length()-1]=r,t^(1<<len(source));source.append(gi)
    for gi in full:
        x,y,z=GP[gi];r,t=reduce(x^y)
        if r:continue
        s,u=reduce(y^z)
        if s==0:return ("three-term",gi,[source[j] for j in bits(t)],[source[j] for j in bits(u)])
    return None

def verify(n,L,proof):
    ix,GP=relations(n);Z=sum(1<<ix[t] for m in L for t in C(bits(m),3))
    def xor(ids):
        row=0
        for i in ids:
            U=[u for u in GP[i] if not u&Z];assert len(U)==2
            row^=U[0]^U[1]^1
        return row
    if proof[0]=="parity":assert xor(proof[1])==1
    else:
        _,k,A,B=proof;x,y,z=GP[k];assert not (x|y|z)&Z
        assert xor(A)==x^y and xor(B)==y^z

t0=time.monotonic()
catalog=[()];bad={};bucket=defaultdict(list)
def countkey(L):return tuple(sorted(Counter(map(pc,L)).items()))
for n in range(3,10):
    catalog=list(unique(n,(T for A in catalog for T in extensions(n-1,A))))
    counts=Counter()
    for j,L in enumerate(catalog):
        cert=obstruction(n,L)
        if cert:
            verify(n,L,cert)
            tag=(n,j);bad[tag]=(L,cert);counts[cert[0]]+=1
            key,structure=sig(n,L)
            bucket[n,countkey(L)].append((key,structure,tag))
    print("n/structures/directly nonorientable",n,len(catalog),dict(counts),flush=True)

def full_lines(R,B,O):
    H=[];F=[]
    for n,off,(p,l) in ((8,0,R),(9,8,B)):
        p=p+[1<<x for x in range(n) if not any(m>>x&1 for m in p)]
        H.extend((m<<off)|(1<<17) for m in p if pc(m)>1)
        f=sorted(l+[mask(ij) for ij in C(range(n),2) if not any(m&mask(ij)==mask(ij) for m in p+l)])
        F.extend(m<<off for m in f)
    assert len(F)==len(O)
    H.extend(m|(1<<x) for m,x in zip(F,O))
    return H

bc=np.array([pc(v) for v in range(1<<18)],dtype=np.uint8)
sub={n:np.array([mask(t) for t in C(range(18),n)],dtype=np.int32) for n in range(7,10)}
used=Counter();maps=[];uncovered=[]
for a,(R,B,OO) in enumerate(covers):
    for j,O in enumerate(OO):
        H=full_lines(R,B,O);found=False
        for n in range(7,10):
            X=sub[n];counts=np.zeros((n+1,len(X)),dtype=np.uint8)
            for L in H:
                k=bc[X&L]
                for l in range(3,min(pc(L),n)+1):
                    counts[l]+=(k==l)
            wanted=sorted((ck,rows) for (size,ck),rows in bucket.items() if size==n)
            for ck,rows in wanted:
                ok=np.ones(len(X),dtype=bool)
                for k in range(3,n+1):ok&=(counts[k]==dict(ck).get(k,0))
                for u in X[ok].tolist():
                    order=bits(u);remap={v:k for k,v in enumerate(order)}
                    L=tuple(sorted(mask(remap[i] for i in bits(m&u)) for m in H if pc(m&u)>=3))
                    key,A=sig(n,L)
                    for key2,S,tag in rows:
                        if key!=key2:continue
                        f=iso(S,A)
                        if f is None:continue
                        im=tuple(order[i] for i in f)
                        pattern,cert=bad[tag]
                        # Check each zero AND nonzero bracket of this restriction.
                        for t in C(range(n),3):
                            assert any(mask(t)&m==mask(t) for m in pattern)==any(
                                (v:=mask(im[x] for x in t))&m==v for m in H)
                        used[tag]+=1;maps.append((a,j,tag,im));found=True
                        break
                    if found:break
                if found:break
            if found:break
        if not found:uncovered.append((a,j))
print("61 full parity leaves: certified by <=9-point restriction",len(maps),
      "without such a direct restriction",len(uncovered),"seconds",round(time.monotonic()-t0,1))
print("types and multiplicities",sorted(used.items()))
for tag in sorted(used):
    L,cert=bad[tag]
    print("canonical forbidden restriction",tag,"long line masks",list(L),"GP certificate",cert)
print("remaining full-size certificates needed",uncovered)
print("restriction embeddings (canonical minor labels -> full labels)",maps)
```
