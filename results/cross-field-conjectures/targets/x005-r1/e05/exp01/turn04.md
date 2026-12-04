```python
from pathlib import Path
import base64, json, sys, tempfile, time, zlib

root = Path(tempfile.mkdtemp(prefix="k4-cert-", dir=Path.cwd())).resolve()
print("Artifact directory:", root, flush=True)

(root / "verify.py").write_text(r'''
from collections import Counter, deque
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from struct import Struct
import gzip, json, sys

KEY = Struct("<8B8H")
END = 32767
MODES = ("ordinary","edges","dom")

def check(ok, msg):
    if not ok:
        raise ValueError(msg)

@lru_cache(None)
def bits(p):
    return tuple(i for i in range(16) if p >> i & 1)

def words(w=()):
    if len(w)==8:
        yield w
        return
    for i in range(min(4,max(w,default=-1)+2)):
        if w.count(i)<2:
            yield from words(w+(i,))

@lru_cache(None)
def lattice(gens):
    a=set(gens)
    while True:
        b=a|{x&y for x,y in combinations(a,2)}|{x|y for x,y in combinations(a,2)}
        if b==a:
            return tuple(sorted(a))
        a=b

@lru_cache(None)
def constants(c):
    used=0
    d=[1]
    s=[0]*9
    for i,x in enumerate(c):
        used |= 1<<x
        d.append(sum(1<<h for h in range(16) if h&~used==0))
        s[7-i]=s[8-i]|1<<c[7-i]
    live=tuple(sum(1<<h for h in range(16) if h|a==15) for a in s)
    return tuple(d),live

def closure(t,d):
    return lattice(tuple(sorted({x&d for x in (*t,END)})))

@lru_cache(None)
def pull(w,b,d):
    return sum(1<<h for h in bits(d) if w>>(h|b)&1)

@lru_cache(None)
def image(p,b):
    return sum(1<<h for h in {x|b for x in bits(p)})

def keys(c):
    d,_=constants(c)
    def back(i,t):
        if i<0:
            yield KEY.pack(*c,*t)
            return
        for e in sorted({pull(w,1<<c[i],d[i]) for w in closure(t,d[i+1])}):
            yield from back(i-1,(e,)+t)
    yield from back(7,())

def abstract(raw):
    a=KEY.unpack(raw)
    c,t=a[:8],a[8:]
    d,L=constants(c)
    ns=[]
    for g in range(9):
        for p in closure(t[g:],d[g]):
            ns.append((g,g,0,p,d[g],p))
        if g<8:
            b=1<<c[g]
            ns.append((g,g+1,b,t[g],image(d[g],b),image(t[g],b)))
    start=next(i for i,(j,k,b,e,D,w) in enumerate(ns) if j==k==0 and w&1)
    return ns,L,start

def replay(raw,mode,record):
    ns,L,start=abstract(raw)
    n=len(ns)
    r=bytes.fromhex(record[1])
    check(len(r)==n,"wrong witness count")
    r=[(v&15,v>>4) for v in r]
    if mode=="ordinary":
        f=record[2]
        check(type(f)==int and 0<=f<65536,"bad occurrence update flags")
    else:
        width=(n+7)//8
        data=bytes.fromhex(record[2])
        check(len(data)==2*n*width,"wrong edge-table size")
        U=[int.from_bytes(data[i:i+width],"little") for i in range(0,len(data),width)]
        check(all(u>>n==0 for u in U),"nonzero table padding")

    reached=[0]*(2*n)
    reached[2*start]=1
    done=[0]*(2*n)
    queue=deque([2*start])
    authorized={}
    stats=[0,0,0,0]
    while queue:
        s=queue.popleft()
        v,q=divmod(s,2)
        H=reached[s]&~done[s]
        if not H:
            continue
        done[s]|=H
        j0,g,b0,_,D,w=ns[v]
        x=r[v][q]
        check(x!=15 and (w&L[g])>>x&1,("missing/invalid witness",v,q,x))
        check(not H&~(D&w&L[g]),("invalid actual histories",v,q,H))
        if mode!="dom":
            check(all(h&~x==0 for h in bits(H)),("not ordinary domination",v,q,x,H))
        if s not in authorized:
            rows=[]
            for z,(j,k,b,e,_,_) in enumerate(ns):
                if j<g or not (e>>x&1):
                    continue
                a=e&D
                if w&~a and a&~w:
                    continue
                m=((f>>(2*j+q)&1) if b else q) if mode=="ordinary" else U[s]>>z&1
                rows.append((z,k,b,e,2*z+m,j==k==g))
            authorized[s]=rows
        count=H.bit_count()
        stats[0]+=count
        for z,k,b,e,target,same in authorized[s]:
            check(not H&~e,("successor domination",v,q,x,H,z))
            A=image(H,b)
            check(not A&32768,("full mask reached",v,q,H,z))
            stats[1]+=count
            stats[2]+=count*same
            stats[3]+=count*(same and j0==g)
            fresh=A&L[k]&~reached[target]
            if fresh:
                reached[target]|=fresh
                queue.append(target)
    return stats

def audit(folder, orders):
    folder=Path(folder)
    fs=[gzip.open(folder/(m+".jsonl.gz"),"rt",encoding="ascii") for m in MODES]
    def advance(i):
        line=fs[i].readline()
        return json.loads(line) if line else None
    heads=[advance(i) for i in range(3)]
    counts=Counter()
    stats=[0]*4
    digest=sha256()
    try:
        with (folder/"keys.bin").open("rb") as stream:
            for c in orders:
                for raw in keys(c):
                    check(stream.read(24)==raw,("key stream mismatch",raw.hex()))
                    ids=[i for i,h in enumerate(heads) if h is not None and h[0]==raw.hex()]
                    check(len(ids)==1,("missing/duplicate controller",raw.hex()))
                    i=ids[0]
                    check(len(heads[i])==3,"wrong record arity")
                    try:
                        a=replay(raw,MODES[i],heads[i])
                    except ValueError as err:
                        raise ValueError((raw.hex(),MODES[i],err.args)) from err
                    stats=[x+y for x,y in zip(stats,a)]
                    digest.update(raw)
                    counts[MODES[i]]+=1
                    heads[i]=advance(i)
            check(not stream.read(1) and heads==[None]*3,"unexpected trailing keys")
    finally:
        for f in fs:
            f.close()
    return dict(counts),stats,digest.hexdigest()

if __name__=="__main__":
    print(audit(sys.argv[1], [tuple(map(int,sys.argv[2]))] if len(sys.argv)>2 else words()))
''', encoding="ascii")

(root / "generate.py").write_text(r'''
from itertools import count, combinations
from pathlib import Path
from pysat.solvers import Solver
from verify import KEY,MODES,abstract,bits,keys,words,replay
import gzip,json,sys

def controller(raw):
    ns,L,start=abstract(raw)
    n=len(ns)
    can=[w&L[g] for j,g,b,e,D,w in ns]
    arcs=[]
    for v,(_,g,_,_,D,w) in enumerate(ns):
        row=[]
        for z,(j,k,b,e,_,_) in enumerate(ns):
            if j<g or z==v:
                continue
            ep=e&D
            if (w&~ep) and (ep&~w):
                continue
            if e&can[v]:
                row.append((z,j,k,b,e))
        arcs.append(row)
    for mode in MODES:
        ids=count(1)
        V=lambda:next(ids)
        ordinary=mode=="ordinary"
        dom=mode=="dom"
        slots=2 if dom or ordinary else 1
        X=[[{x:V() for x in bits(p)} for q in range(slots)] for p in can]
        clauses=[]
        for row in X:
            for sl in row:
                clauses.extend([-v for v in vs] for vs in combinations(sl.values(),2 if slots==2 else 3))
        flags=[[V(),V()] for _ in range(8)] if ordinary else []
        update={}
        if not dom:
            clauses.append([X[start][0][0]])
            for v,ar in enumerate(arcs):
                for z,j,k,b,e in ar:
                    for x in bits(e&can[v]):
                        h=x|b
                        if not L[k]>>h&1:
                            continue
                        ys=[y for y in bits(can[z]) if not h&~y]
                        for q in range(slots):
                            neg=-X[v][q][x]
                            if ordinary and b:
                                f=flags[j][q]
                                for m in (0,1):
                                    clauses.append([neg, f if m==0 else -f]+[X[z][m][y] for y in ys])
                            else:
                                clauses.append([neg]+[X[z][q][y] for y in ys])
        else:
            # Search simultaneously for invariant sets of ACTUAL masks.
            # Do not impose recursive domination under edges the controller
            # never authorizes or under histories it never reaches.
            R=[[{h:V() for h in bits(p)} for q in range(2)] for p in can]
            clauses.append([R[start][0][0]])
            for v,ar in enumerate(arcs):
                for q in range(2):
                    for rv in R[v][q].values():
                        clauses.append([-rv,*X[v][q].values()])
                    for z,j,k,b,e in ar:
                        enabled=V()
                        for x in bits(e&can[v]):
                            clauses.append([-X[v][q][x],enabled])
                        f=V()
                        update[v,q,z]=f
                        for h,rv in R[v][q].items():
                            a=h|b
                            if not e>>h&1 or a==15:
                                clauses.append([-rv,-enabled])
                            elif L[k]>>a&1:
                                for m in (0,1):
                                    tail=[R[z][m][a]] if a in R[z][m] else []
                                    clauses.append([-rv,-enabled,f if m==0 else -f]+tail)
        with Solver(name="g4",bootstrap_with=clauses) as S:
            if not S.solve():
                continue
            on={v for v in S.get_model() if v>0}
        reps=[]
        for row in X:
            if slots==2:
                reps.append(tuple(next((x for x,v in sl.items() if v in on),15) for sl in row))
            else:
                xs=[x for x,v in row[0].items() if v in on]
                reps.append(tuple((xs+[15,15])[:2]))
        packed=bytes(x+(y<<4) for x,y in reps).hex()
        if ordinary:
            payload=sum(1<<(2*j+q) for j in range(8) for q in range(2) if flags[j][q] in on)
        else:
            U=[]
            width=(n+7)//8
            for v,ar in enumerate(arcs):
                for q,x in enumerate(reps[v]):
                    mask=q<<v  # Identity on every uncolored same-type edge.
                    if x!=15:
                        for z,j,k,b,e in ar:
                            if not (e>>x&1):
                                continue
                            if dom:
                                m=int(update[v,q,z] in on)
                            elif L[k]>>(x|b)&1:
                                m=next(m for m,y in enumerate(reps[z]) if y!=15 and not (x|b)&~y)
                            else:
                                m=0
                            mask|=m<<z
                    U.append(mask.to_bytes(width,"little"))
            payload=b"".join(U).hex()
        return mode,[raw.hex(),packed,payload]
    return None

def generate(folder,orders):
    folder=Path(folder)
    fs={m:gzip.open(folder/(m+".jsonl.gz"),"wt",encoding="ascii",compresslevel=2) for m in MODES}
    try:
        with (folder/"keys.bin").open("xb") as keyfile:
            for c in orders:
                for raw in keys(c):
                    sol=controller(raw)
                    if sol is None:
                        a=KEY.unpack(raw)
                        raise RuntimeError(("first unsynthesized key",a[:8],a[8:],raw.hex()))
                    mode,record=sol
                    fs[mode].write(json.dumps(record,separators=(",",":"))+"\n")
                    keyfile.write(raw)
    finally:
        for f in fs.values():
            f.close()

if __name__=="__main__":
    generate(sys.argv[1],[tuple(map(int,sys.argv[2]))] if len(sys.argv)>2 else words())
''', encoding="ascii")

(root / "FORMAT.txt").write_text("""\
Run generate.py DIR and then verify.py DIR in a fresh existing directory.
With an additional eight-digit word both commands restrict to that order.
Only generation needs python-sat. Verification uses only Python stdlib.
keys.bin records are <8B8H: restricted-growth color indices, then the
eight entry predicates, bit H testing visited mask H. Sort by order,
then by reversed entry tuple. Each gzip JSON-lines stream lists in key
order [key_hex, packed_witnesses_hex, update_payload]. Nodes are in
increasing gap order, within each gap the uncolored predicates in
increasing order, then (if present) its following colored occurrence.
Low/high witness nibbles correspond to bits 0/1; 15 means unused.
Ordinary updates are a 16-bit integer: bit 2*j+q on entering occurrence
j; uncolored edges preserve q. Other payloads are dense little-endian
bit rows indexed by 2*v+q; column z gives the update on v->z.

For an empty target Adam wins positionally. Otherwise add unreachable
second occurrences where needed, give every old sink an edge to a
common fresh uncolored sink instead of its loop, and prepend a forced
uncolored start. Undo the prefix by absorbing its updates into q0.
D_g consists of subsets of the colors in the first g occurrences.
Restriction to these masks commutes with union and intersection. A
source-domain mask is still in the pre-domain at every later exit;
adding the destination color puts it in the post-domain. At a colored
source the post-domain is precisely the image of its prefix domain
under adding that color. Thus projection preserves successor tests on
all actual masks and all selected witnesses. Reverse induction in an
uncolored gap gives a nonempty union/intersection expression in later
colored entries and the terminal test. This covers any finite number
of uncolored vertices without assuming they are bypassed during play.

For each concrete edge restrict the successor entry e to the source
post-domain. At an Eve source w is the intersection, so w is contained
in each e. At an Adam source w is the union, so each e is contained in
w, and at least one e contains the selected x in w. Thus all necessary
concrete edges pass the verifier's comparability filter. Choose an
authorized successor at Adam sources, and the certified fixed output
bit on each traversed edge. The verifier propagates actual histories
through every authorized type edge, even within a gap and from a type
to itself. It checks full before retirement. If an actual mask omits
a color absent in the remaining suffix, no continuation can add it;
arbitrary actions or updates on that retired history are harmless and
do not require another bit. Arbitrary defaults also totalize moves
on unreachable vertex/bit pairs.
""", encoding="ascii")

# Keep the sources transportable even if the next runner has an empty cwd.
bundle = {p.name:p.read_text() for p in sorted(root.iterdir())}
encoded = base64.b85encode(zlib.compress(json.dumps(bundle).encode(),9)).decode()
print("Rebuildable source bundle (b85/zlib/JSON):", encoded, flush=True)
sys.path.insert(0,str(root))
import generate, verify
c=(0,1,2,3,0,1,3,2)
t=(1,3,5,19,13311,24415,32639,30719)
raw=verify.KEY.pack(*c,*t)
assert raw in set(verify.keys(c))
sol=generate.controller(raw)
if sol is None:
    print("Isolated key still lacks even the actual-mask invariant certificate:", raw.hex(), c,t)
else:
    mode,record=sol
    print("Isolated key:",raw.hex(),"class:",mode,"independent replay:",
          verify.replay(raw,mode,record),flush=True)
    (root/"isolated.json").write_text(json.dumps([mode,record])+"\n")
    ts=time.monotonic()
    generate.generate(root,[c])
    print("Full isolated-order synthesis seconds:",round(time.monotonic()-ts,2),flush=True)
    ts=time.monotonic()
    print("Independent file audit (classes; triples, transitions, same-post-gap, strictly uncolored same-gap; key SHA):",
          verify.audit(root,[c]),"seconds:",round(time.monotonic()-ts,2),flush=True)
```
