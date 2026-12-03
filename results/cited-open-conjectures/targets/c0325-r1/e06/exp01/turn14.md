```python
from itertools import combinations as C
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from tempfile import mkdtemp
import json, time, zlib

hexdata = """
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
buf=bytes.fromhex(hexdata)
assert (len(buf),zlib.crc32(buf))==(1270,0xbbda14c4)
catalog=json.loads(zlib.decompress(buf))
E=tuple(range(18));p=17;ALL=(1<<18)-1
triples=list(C(E,3))
ix={t:i+1 for i,t in enumerate(triples)}
def bits(m):
    while m:
        u=m&-m;yield u.bit_length()-1;m-=u
def unpack(n,compact):
    P,L=compact
    P=sorted(P+[1<<x for x in range(n) if not any(t>>x&1 for t in P)])
    F=sorted(L+[(1<<i)|(1<<j) for i,j in C(range(n),2)
                if not any(t>>i&1 and t>>j&1 for t in P+L)])
    return P,F
def flats(R,B,owners):
    H=[];F=[]
    for n,off,sk in ((8,0,R),(9,8,B)):
        par,finite=unpack(n,sk)
        H.extend((m<<off)|(1<<p) for m in par)
        F.extend(m<<off for m in finite)
    assert len(owners)==len(F)
    assert set(owners)==set(range(17))
    for L,x in zip(F,owners):
        assert (x<8)!=(L<256)
        H.append(L|(1<<x))
    assert all((u&v).bit_count()<=1 for u,v in C(H,2))
    H.extend((1<<i)|(1<<j) for i,j in C(E,2) if not any(m>>i&1 and m>>j&1 for m in H))
    parts=(255,((1<<17)-256),1<<17)
    assert all(sorted(k for A in parts if (k:=(A&m).bit_count()))[0]==1 and
               sum(bool(m&A) for A in parts)==2 for m in H)
    for i in E:
        assert any(m>>i&1 and any(not(A>>i&1) and (A&m).bit_count()>=2 for A in parts) for m in H)
    return sorted(H)

# Each relation is indexed in lexicographic order (q,a,b,c,d), a<b<c<d.
# Bit 0 in a linear form is the constant; bit j>0 is sign(variable j).
gp=[];info=[]
def br(q,a,b):
    v=ix[tuple(sorted((q,a,b)))]
    return (v, int(((q>a)+(q>b)+(a>b))%2))
for q in E:
    for a,b,c,d in C([i for i in E if i!=q],4):
        T=[]
        for i,j,k,l,sgn in ((a,b,c,d,0),(a,c,b,d,1),(a,d,b,c,0)):
            u,s=br(q,i,j);v,t=br(q,k,l)
            T.append(((1<<u)|(1<<v))^(s^t^sgn))
        gp.append(tuple(T));info.append((q,a,b,c,d))
assert len(gp)==42840

def put(D,row):
    while row>1:
        j=row.bit_length()-1
        if j not in D:D[j]=row;return True
        row^=D[j]
    return not row
def normalizer(D):
    # Compute once per basis, then reduce sparse queries by table lookup.
    value=[1<<i for i in range(817)]
    for j in sorted(D):
        u=D[j]^(1<<j);v=0
        while u:
            b=u&-u;v^=value[b.bit_length()-1];u-=b
        value[j]=v
    @lru_cache(None)
    def norm(u):
        v=0
        while u:
            b=u&-u;v^=value[b.bit_length()-1];u-=b
        return v
    return norm

# Proof: base equations are ALL GP relations with exactly two nonzero
# products. Optional steps [k,i,j] assert that products i,j of relation k
# have forced equal signs; hence its third product has opposite sign.
# The terminal relation has all three product signs forced equal.
def equations(Z):
    D={};full=[];baseids=[]
    for k,T in enumerate(gp):
        V=[u for u in T if not u&Z]
        if len(V)==2:
            row=V[0]^V[1]^1
            baseids.append((k,row))
            assert put(D,row),("unexpected raw parity contradiction",k)
        elif len(V)==3:full.append(k)
        else:assert not V,("invalid matroid support",info[k])
    return D,baseids,full
def search(Z):
    D,B,G=equations(Z)
    steps=[]
    while True:
        norm=normalizer(D);extra=[]
        for k in G:
            T=gp[k];z=[norm(u) for u in T]
            if z[0]==z[1]==z[2]:return B,steps,k
            for i,j,h in ((0,1,2),(0,2,1),(1,2,0)):
                if z[i]==z[j] and (z[i]^z[h])!=1:
                    extra.append((k,i,j,h));break
        if not extra:return B,steps,None
        # Apply one implied equation, then recompute all normal forms.
        k,i,j,h=extra[0];steps.append((k,i,j))
        assert put(D,gp[k][i]^gp[k][h]^1)

def check(Z,baseids,steps,last):
    # Independent verifier: pivot elimination from low to high. For each
    # asserted equality, adjoining the contrary equality must yield 0=1.
    D={}
    def reduce_low(x):
        while x>>1:
            b=(x&~1)&-(x&~1)
            if b not in D:break
            x^=D[b]
        return x
    def insert(x):
        x=reduce_low(x)
        assert x!=1
        if x:D[(x&~1)&-(x&~1)]=x
    for k in baseids:
        T=[u for u in gp[k] if not u&Z];assert len(T)==2
        insert(T[0]^T[1]^1)
    for k,i,j in steps:
        T=gp[k];assert all(not u&Z for u in T)
        assert reduce_low(T[i]^T[j])==0
        insert(T[i]^T[3-i-j]^1)
    T=gp[last]
    assert all(not u&Z for u in T)
    assert reduce_low(T[0]^T[1])==reduce_low(T[1]^T[2])==0

def core(B,k):
    # Obtain an explicit XOR decomposition of each of the two forced
    # equalities. Only independent rows need provenance bits.
    D={};sources=[]
    def reduce(x):
        v=0
        while x>1:
            j=x.bit_length()-1
            if j not in D:break
            r,t=D[j];x^=r;v^=t
        return x,v
    for gi,row in B:
        r,t=reduce(row)
        assert r!=1
        if r:
            D[r.bit_length()-1]=r,t^(1<<len(sources));sources.append(gi)
    T=gp[k];out=[]
    for a,b in ((0,1),(1,2)):
        r,t=reduce(T[a]^T[b]);assert r==0
        out.append([sources[h] for h in bits(t)])
    return out

outdir=Path(mkdtemp(prefix="raw_gp_cert_",dir="."))
records=[];miss=[];first=None;size=Counter();ranks=Counter();t0=time.monotonic()
for n,(R,B,ownersets) in enumerate(catalog):
    for j,O in enumerate(ownersets):
        H=flats(R,B,O)
        Z=sum(1<<ix[t] for m in H for t in C(bits(m),3))
        base,steps,k=search(Z)
        if k is None:
            miss.append((n,j));continue
        if not steps:
            xor=core(base,k)
            for ii,(a,b) in enumerate(((0,1),(1,2))):
                row=0
                for gi in xor[ii]:
                    U=[u for u in gp[gi] if not u&Z];assert len(U)==2
                    row^=U[0]^U[1]^1
                assert row==gp[k][a]^gp[k][b]
            ids=sorted(set(xor[0]+xor[1]))
        else:
            ids=[h for h,r in base];xor=None
        check(Z,ids,steps,k)
        ranks[len(steps)]+=1;size[len(ids)]+=1
        records.append([n,j,ids,steps,k])
        if first is None or len(ids)<first[0]:first=(len(ids),n,j,k,xor,R,B,O)
    print("Skeleton",n,"covers",len(ownersets),"cumulative verified",len(records),
          "unresolved",len(miss),"seconds",round(time.monotonic()-t0,1),flush=True)

proof=json.dumps({"inputs":catalog,"proofs":records},separators=(",",":")).encode()
(outdir/"raw-gp-proofs.json.zlib").write_bytes(zlib.compress(proof,9))
print("Verified proofs",len(records),"unresolved",miss,"implication steps",sorted(ranks.items()),
      "range of base equations used",(min(size),max(size)) if size else None,
      "archive sha256",sha256(proof).hexdigest())
if first:
    sz,n,j,k,xor,R,B,O=first
    print("Smallest proof: skeleton/owner indices",n,j,"input",R,B,O)
    print("Terminal GP",info[k],"XOR witnesses (GP indices)",xor)
    if xor:
        print("Witness decoding:",[(i,info[i]) for i in sorted(set(xor[0]+xor[1]))])
# Transfer just the certificate indices. Inputs are already in turn 13.
cert=zlib.compress(json.dumps(records,separators=(",",":")).encode(),9)
print("Certificate index package length/CRC32",len(cert),hex(zlib.crc32(cert)))
if len(cert)<=5800:print(cert.hex())
```
