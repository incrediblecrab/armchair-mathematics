```python
from itertools import combinations as C, permutations, product
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import mkdtemp
import base64, json, zlib
import sympy as sp
from pysat.solvers import Solver

# Produce ordinary, independently RUP-checkable CNFs for the final 16
# skeleton pairs. A selector chooses one of that pair's enumerated parity
# leaves. It suffices to retain the GP clauses of an eight-element
# restriction: UNSAT of this weaker CNF implies UNSAT of the full one.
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
raw=bytes.fromhex(h)
assert (len(raw),zlib.crc32(raw))==(1270,0xbbda14c4)
catalog=json.loads(zlib.decompress(raw))
L=(19,37,42,73,84,134,152,224)
def mask(T): return sum(1<<i for i in T)
def zero(T): return any(mask(T)&m==mask(T) for m in L)
def parity(T): return (-1)**sum(x>y for x,y in C(T,2))
tri=list(C(range(8),3))
signvar={t:k+1 for k,t in enumerate(tri)}
def br(i,j,k):
    t=(i,j,k);s=tuple(sorted(t))
    return 0 if zero(s) else parity(t)*signvar[s]

core=[];profile=Counter()
for q in range(8):
    for a,b,c,d in C([x for x in range(8) if x!=q],4):
        T=[(br(q,a,b),br(q,c,d)),(-br(q,a,c),br(q,b,d)),(br(q,a,d),br(q,b,c))]
        T=[u for u in T if all(u)]
        profile[len(T)]+=1
        if not T:continue
        assert len(T)>=2
        for sign in (-1,1):
            for vals in product((-1,1),repeat=len(T)):
                # Forbid each truth assignment giving only this product sign.
                core.append(tuple(v for (x,y),z in zip(T,vals) for v in (-x*z,-y*z*sign)))

# Choose a gauge using only legitimate element reorientations. The
# incidence vectors of these brackets are independent over F2, so any
# chirotope can be reoriented to make all of them positive at once.
basis={};gauge=[]
for t in tri:
    if zero(t):continue
    u=mask(t)
    while u and u.bit_length() in basis:u^=basis[u.bit_length()]
    if u:
        basis[u.bit_length()]=u;gauge.append(t);core.append((signvar[t],))
assert len(gauge)==8
with Solver(name="g4",bootstrap_with=core,with_proof=True) as s:
    assert not s.solve()
    P=[tuple(map(int,row.split()[:-1])) for row in s.get_proof() if not row.startswith("d")]
if not P or P[-1]:P.append(())
# Independent RUP, using simple unit propagation and no calls to the solver.
def check(F,proof):
    F=list(F)
    for clause in proof:
        assignment={-x for x in clause}
        while True:
            new=set();fail=False
            for row in F:
                if any(x in assignment for x in row):continue
                pending=[x for x in row if -x not in assignment]
                if not pending:fail=True;break
                if len(pending)==1:new.add(pending[0])
            if fail or any(-x in new for x in new):break
            assert new-assignment,("not RUP",clause)
            assignment.update(new)
        F.append(clause)
    assert proof[-1]==()
check(core,P)
print("8-element obstruction: GP live-term histogram",sorted(profile.items()),
      "CNF clauses",len(core),"checked RUP additions",len(P),"gauge",gauge,flush=True)

def full(R,B,O):
    lines=[];finite=[]
    for n,off,(p,l) in ((8,0,R),(9,8,B)):
        p=p+[1<<x for x in range(n) if not any(m>>x&1 for m in p)]
        lines.extend(m<<off|1<<17 for m in p)
        f=sorted(l+[mask(t) for t in C(range(n),2) if not any(mask(t)&m==mask(t) for m in p+l)])
        finite.extend(m<<off for m in f)
    assert len(finite)==len(O)
    lines.extend(m|1<<x for m,x in zip(finite,O))
    pencil=[[0]*18 for _ in range(18)]
    for i,j in C(range(18),2):
        found=[m for m in lines if m>>i&1 and m>>j&1]
        assert len(found)<=1
        pencil[i][j]=pencil[j][i]=found[0] if found else (1<<i|1<<j)
    return pencil
def embedding(f):
    for a,b,c,d in permutations(range(18),4):
        U=(1<<a)|(1<<b)|(1<<c)|(1<<d)
        if any(f[x][y]>>z&1 for x,y,z in C((a,b,c,d),3)):continue
        v=f[a][c]&f[b][d]&~U
        if not v:continue
        assert v.bit_count()==1
        e5=v.bit_length()-1
        cand=f[a][b]&~U
        while cand:
            bit=cand&-cand;cand^=bit;e4=bit.bit_length()-1
            v6=f[a][d]&f[c][e4]&~(U|v|bit)
            v7=f[b][c]&f[d][e4]&~(U|v|bit)
            if not v6 or not v7 or v6==v7:continue
            assert v6.bit_count()==v7.bit_count()==1
            im=(a,b,c,d,e4,e5,v6.bit_length()-1,v7.bit_length()-1)
            if all(bool(f[im[x]][im[y]]>>im[z]&1)==zero((x,y,z)) for x,y,z in tri):return im
    raise AssertionError("no embedding")

# The full formulas share 816 bracket sign variables; selector s fixes
# its own zero support. For an UNSAT relaxation it is enough to include
# only the restriction clauses that can actually participate in the proof.
fullix={t:i+1 for i,t in enumerate(C(range(18),3))}
root=Path(mkdtemp(prefix="owner_leaf_drup_",dir="."))
manifest=[];sizes=[]
def asciirows(rows):return "".join(" ".join(map(str,(*c,0)))+"\n" for c in rows).encode()
for n,(R,B,OO) in enumerate(catalog):
    picks=tuple(817+j for j in range(len(OO)))
    F=[picks]+[(-u,-v) for u,v in C(picks,2)];proof=[];emb=[]
    for s,O in zip(picks,OO):
        im=embedding(full(R,B,O));emb.append(im)
        subst={}
        for t in tri:
            img=tuple(im[i] for i in t)
            subst[signvar[t]]=parity(img)*fullix[tuple(sorted(img))]
        def guarded(c):
            return (-s,)+tuple(subst[abs(u)]*(1 if u>0 else -1) for u in c)
        F.extend(guarded(c) for c in core)
        proof.extend(guarded(c) for c in P)
    proof.append(())
    check(F,proof)
    cnf=f"p cnf {picks[-1]} {len(F)}\n".encode()+asciirows(F)
    drup=asciirows(proof)
    for ext,data in (("cnf",cnf),("drup",drup)):
        (root/f"{n:02d}.{ext}.zlib").write_bytes(zlib.compress(data,9))
    manifest.append([n,R,B,OO,emb,sha256(cnf).hexdigest(),sha256(drup).hexdigest()])
    sizes.append((len(F),len(proof)))
print("Checked selector-conditioned formulas",len(manifest),"leaves",sum(len(z[3]) for z in manifest),
      "total CNF clauses / RUP additions",tuple(map(sum,zip(*sizes))),flush=True)
raw=json.dumps(manifest,separators=(",",":")).encode()
(root/"manifest.json.zlib").write_bytes(zlib.compress(raw,9))
print("manifest sha256",sha256(raw).hexdigest(),"portable common DRUP (zlib/base64)",
      base64.b64encode(zlib.compress(asciirows(P),9)).decode(),flush=True)

# Human-checkable real obstruction, separately from the chirotope proof:
# labels 0,1,2,3 are a projective frame. The first seven required line
# incidences determine the coordinates below up to t. The last line cannot exist.
t=sp.symbols("t",real=True)
V=sp.Matrix([[1,0,0],[0,1,0],[0,0,1],[1,1,1],[1,t,0],[1,0,1],[1,t,t],[0,1-t,1]])
dets=[sp.factor(V.extract([i for i in range(8) if m>>i&1],[0,1,2]).det()) for m in L]
assert dets==[0]*7+[t*t-t+1] and sp.expand(4*dets[-1]-(2*t-1)**2)==3
print("Projective-frame determinants in line-mask order",list(L),dets,
      "; 4*det(5,6,7)=(2*t-1)^2+3")
```
