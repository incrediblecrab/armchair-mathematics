```python
import base64, json, tempfile, time, zlib
from itertools import combinations, permutations, product
from pathlib import Path
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Minisat22

work = Path("/tmp/three-port-qkhazh3j")
if (work / "roots.json").is_file():
    roots = json.loads((work / "roots.json").read_bytes())
else:
    work = Path(tempfile.mkdtemp(prefix="three-port-"))
    packed = """c-oCt$!^;~4E>j!b!fa~>1E`M)tM13$cAA=$^ywz&?H^ppaGf!Mf>d?&L(OJnwy7@A|D@@<o6N(d-U=8!)<hw-0mLy&u`(UkUwP8;3Jxv=g$}#kFB1ieMHC61P#T#>KY#JWpGy)`!r?iy>Jfm=mf3uQx<b)HSf<0$y+ZBqZH4iT0b%GqY@<(_l_opnYN`X5`7w-qcug(*jcq_G>hiOUMZR7#Cv9}dm)$WedWAQtW9<JAn)iDk(G|U46)IYX$!B3?=(8IJPKYa!oy@Ml7)iH;O%U>Sek9-bt<Z|MO@8g(&1(zJQ5qee{m&%=%Q^9XIw2~F7wxlP(5*EA>MJtYfyP!xB9rMVS(S)!16;)NNO-T){kR!xu_srR$O=&<PXan2H#;TAOX<Xgkl7k+PZbnGvl%~F0$)l;5KWrZO}>31dg*vvV|^49DG5>m|>M%9D)clW8U#EtmY()kxX(;KL+S(GIzN(`kmFe=!!D8P?nK+#+0ChNswY<jjM(3Nhbu6Av$j>m8P7Ys{sH>a%gq35%61s+rAHS3^QapgLaGw=^RUJzqO=yR>Kj^Wn;KVHq3>vV%KScGx8j_Em2%IW#7nF<e41+#c=>Q<S!MOe`lsm=>QE|TYqAb9bdOx2wFBhvS&^>m4L1DCH`M?l<wo8Ibn@Kfvx1N7O8AhQ76MS7tr~5;-Qp-PFp=(66xkv>eN(T(TNV!E$6fnnDi^vrn7*?;jUpc#M}ZPc)b;ye1xtB->zk4SmiyP{Bebq0I|YRef5gZomsteOIG<XyNQu8xMHInvL9y1tP)~<c<3=Z3vlnwyg?xoIM4k|K8{e(<u|kDA?*&kOEUul-A?`WUfUy}#*QW7wy}daIJ<TXH-1bXEIK2`jIq0RXE%6ubw}K)wdn#_zvJNSgz7nZN&R9JT;Hx`!rqcSgethe`ol1LH#c`0F6oU7umu5+FxjH82m!uWvMx&x_2zX#a}KAr8`hrfdh}!zOAz*JN#N6PoQi~%!<}%`P*mb+WML30wGzB{P5eJd8pOrsV&nfh5~Ir9W{^<*p{3?QVWC&vA*T~nChi2*;~P+J$2P!E?iHS@iy`Xg=;nrr@|`C{`?|)}^s1V!+%o8~4A5g&4Pyess?{2ezj&W2%K7IXbZXy5"""
    roots = json.loads(zlib.decompress(base64.b85decode(packed)))
    (work / "roots.json").write_text(json.dumps(roots))
print("Workspace:", work, flush=True)

# A local state is (pendant color, mask of strong colors on the two other edges).
states = sorted({(q, sum(1 << (x-2) for x in (a,b) if x >= 2))
                 for q in range(6) for a,b in combinations(range(6),2) if q not in (a,b)})
si = {s:i for i,s in enumerate(states)}
renames = []
for w,s in product(permutations(range(2)), permutations(range(2,6))):
    p = w+s
    renames.append([si[p[q],sum(1 << (p[k+2]-2) for k in range(4) if m>>k&1)]
                    for q,m in states])
D = len(states)
orb = np.full((D,D,D), -1, dtype=np.int16)
reps = []
sizes = []
for a,b,c in product(range(D), repeat=3):
    if orb[a,b,c] < 0:
        o = {(p[a],p[b],p[c]) for p in renames}
        for t in o:
            orb[t] = len(reps)
        reps.append((a,b,c))
        sizes.append(len(o))
assert sum(sizes) == D**3
perms = list(permutations(range(3)))
trans = np.array([[orb[tuple(t[i] for i in p)] for t in reps] for p in perms])
np.savez_compressed(work/"index.npz", states=states, orb=orb, reps=reps, sizes=sizes, trans=trans)
print("Local states, labeled triples, color orbits:", D,D**3,len(reps),flush=True)

def signature_row(g,r):
    n = len(g)
    ports = sorted(g[r])
    h = g.copy()
    h.remove_node(r)
    h.add_edges_from((u,n+i) for i,u in enumerate(ports))
    e = sorted(tuple(sorted(t)) for t in h.edges)
    ix = {t:i for i,t in enumerate(e)}
    def x(i,c):
        return 1+6*i+c
    cnf = []
    for i in range(len(e)):
        vs = [x(i,c) for c in range(6)]
        cnf.append(vs)
        cnf.extend([-u,-v] for u,v in combinations(vs,2))
    for j,(a,b) in enumerate(e):
        for i,(u,v) in enumerate(e[:j]):
            if a in (u,v) or b in (u,v):
                lo = 0
            elif a in h[u] or b in h[u] or a in h[v] or b in h[v]:
                lo = 2
            else:
                continue
            cnf.extend([-x(i,c),-x(j,c)] for c in range(lo,6))
    # Assumption literal for each full port state. Its implications impose
    # both the presence and the absence bits, not just an upper bound.
    sel = []
    base = 6*len(e)
    for k,u in enumerate(ports):
        j = ix[u,n+k]
        inc = [i for i,t in enumerate(e) if u in t and i!=j]
        assert len(inc)==2
        ss = []
        for l,(q,m) in enumerate(states):
            z = base+1+k*D+l
            ss.append(z)
            cnf.append([-z,x(j,q)])
            for s in range(4):
                v,w = (x(i,2+s) for i in inc)
                if m>>s&1:
                    cnf.append([-z,v,w])
                else:
                    cnf.extend(([-z,-v],[-z,-w]))
        sel.append(ss)
    A,B,C = sel
    with Minisat22(bootstrap_with=cnf) as sat:
        return np.fromiter((sat.solve(assumptions=[A[a],B[b],C[c]]) for a,b,c in reps),
                           dtype=np.bool_, count=len(reps))

jobs = [(code,r) for code in sorted(roots,key=lambda c:(len(c),c)) for r in roots[code]]
assert len(jobs)==567
start = time.monotonic()
rows = []
path = work/"rows.bin"
width = (len(reps)+7)//8
old = path.read_bytes() if path.exists() else b""
assert len(old)%width==0 and len(old)//width<=len(jobs)
with path.open("ab") as out:
    for i,(code,r) in enumerate(jobs):
        if i*width<len(old):
            row = np.unpackbits(np.frombuffer(old[i*width:(i+1)*width],np.uint8),
                                bitorder="little")[:len(reps)].astype(bool)
        else:
            row = signature_row(nx.from_graph6_bytes(code.encode()),r)
            out.write(np.packbits(row,bitorder="little").tobytes())
            out.flush()
        rows.append(row)
        if i in (0,2,12,76) or (i+1)%100==0 or i+1==len(jobs):
            print("Rooted fragments finished:",i+1,"seconds:",round(time.monotonic()-start,1),flush=True)
        if time.monotonic()-start>242:
            break

def mask(row):
    return int.from_bytes(np.packbits(row,bitorder="little").tobytes(),"little")

oriented = {}
for (code,r),row in zip(jobs,rows):
    for pi,t in enumerate(trans):
        oriented.setdefault(mask(row[t]),(code,r,pi))
minimal = []
for m in sorted(oriented,key=int.bit_count):
    if not any((s&m)==s for s in minimal):
        minimal.append(m)
W = np.array(sizes)
print("Completed:",len(rows),"/",len(jobs),"distinct ordered relations:",len(oriented),
      "inclusion-minimal:",len(minimal))
for n in (4,6,8,10,12):
    counts = [int(W@row) for (code,r),row in zip(jobs,rows) if ord(code[0])-63==n]
    if counts:
        print("Order, roots, min/max labeled signatures:",n,len(counts),min(counts),max(counts))
print("Minimal relations grouped by a representative rooted graph (before port reordering):")
print(sorted(Counter(oriented[m][:2] for m in minimal).items()))
print("Common exact signature orbits across all ordered relations:",
      np.logical_and.reduce([row[t] for row in rows for t in trans]).sum())
(work/"minimal.json").write_text(json.dumps([[*oriented[m],hex(m)] for m in minimal]))
```
