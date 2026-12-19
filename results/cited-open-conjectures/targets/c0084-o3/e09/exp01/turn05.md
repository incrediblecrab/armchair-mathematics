```python
import base64, ctypes as C, ctypes.util, functools as ft, gzip, hashlib, itertools as it
import json, tempfile, time
from pathlib import Path
from collections import Counter

# Independent direct query: intersect (undetected zeros) x (positive vertices)
# with the full Bruhat order relation, not the two-edge failure relation.
P = C.c_void_p
lib = C.CDLL(ctypes.util.find_library("isl"))
@ft.lru_cache(None)
def fn(name, ret, args):
    f = getattr(lib,"isl_"+name)
    f.argtypes,f.restype = list(args),ret
    return f
ctx = fn("ctx_alloc",P,())()
free = C.CDLL(None).free
free.argtypes,free.restype = [P],None
class Obj:
    def __init__(self,t,p):
        if not p: raise RuntimeError("NULL from libisl: "+t)
        self.t,self.p,self.free=t,p,fn(t+"_free",P,(P,))
    def __del__(self):
        if hasattr(self,"free"): self.free(self.p)
    def copy(self): return fn(self.t+"_copy",P,(P,))(self.p)
    def text(self):
        p=fn(self.t+"_to_str",P,(P,))(self.p)
        if not p: raise RuntimeError("to_str")
        try: return C.string_at(p).decode()
        finally: free(p)
def read(t,s):
    p=fn(t+"_read_from_str",P,(P,C.c_char_p))(ctx,s.encode())
    if not p: raise ValueError(s)
    return Obj(t,p)
def call(name,t,*aa):
    return Obj(t,fn(name,P,(P,)*len(aa))(*(a.copy() for a in aa)))
def op(f,*aa,out=None): return call(aa[0].t+"_"+f,out or aa[0].t,*aa)
def test(f,*aa):
    b=fn(aa[0].t+"_"+f,C.c_int,(P,)*len(aa))(*(a.p for a in aa))
    if b<0: raise RuntimeError(f)
    return bool(b)
def empty(a): return test("is_empty",a)
def co(a): return op("coalesce",a)
def st(s): return read("set","[D,B] -> { [a,b] : "+s+" }")
def pw(s,I):
    return op("intersect_domain",read("pw_aff","[D,B] -> { [a,b] -> [("+s+")] }"),I)
def comb(f,seq): return ft.reduce(lambda a,b:op(f,a,b),seq)

O=[(r,s) for r,s in it.product(range(1,5),repeat=2) if s not in (r,5-r)]
N=[(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1),(1,-1),(-1,1),(0,0)]
V=[(1,0),(0,1),(0,-1),(-1,0)]
lhs=["a","-a","b","-b","a+b","-a-b","a-b","b-a","0"]
def top(key,D,B):
    oi,swap,sa,sb,_,_=key
    a,b=(B,B+D) if swap else (B+D,B)
    return (*O[oi],sa*a,sb*b)
def key_of(v):
    r,s,a,b=v
    return (O.index((r,s)),int(abs(a)<abs(b)),1 if a>=0 else -1,1 if b>=0 else -1,
            min(2,abs(abs(a)-abs(b))),min(1,abs(a),abs(b)))
def inv(v):
    r,s,a,b=v
    R=(r,s,5-s,5-r); A=(a,b,-b,-a)
    i,j=R.index(1),R.index(2)
    return (i+1,j+1,-A[i],-A[j])
def length(v):
    r,s,a,b=v
    return abs(2*a+(r>2))+abs(2*b+(s>2))+abs(a-b+(r>s))+abs(a+b+(r+s>5))
def orient(i):
    r,s=O[i]
    return [O.index(o) for o in [(5-r,s),(r,5-s),(s,r),(5-s,5-r)]]
keys=sorted({key_of(top(k,*k[-2:])) for k in it.product(range(8),range(2),(-1,1),(-1,1),range(3),range(2))})
def invkey(k): return key_of(inv(top(k,*k[-2:])))
assert all(invkey(invkey(k))==k for k in keys)
reps=sorted({min(k,invkey(k)) for k in keys},key=lambda k:(-k[-2],-k[-1],k))

# For every signature slot, symbolically certify its maximum on the entire
# unbounded cone. All terms must have slopes <= the claimed slopes, and an
# anchor maximizer must attain both claimed slopes simultaneously.
subs=[list(it.combinations(range(4),j)) for j in (1,2,3)]
def terms(v):
    r,s,a,b=v
    R=(r,s,5-s,5-r); A=(a,b,-b,-a)
    for p,q in it.product(range(1,5),repeat=2):
        h=[A[i]+int(i+1<=p)-int(R[i]<q) for i in range(4)]
        for sub in subs:
            yield [sum(h[i] for i in ix) for ix in sub]
def certified_offsets(key):
    d,b=key[-2:]
    base,ds,bs=[list(terms(top(key,D,B))) for D,B in [(d,b),(d+1,b),(d,b+1)]]
    sig=[]
    for j,(at,dt,bt) in enumerate(zip(base,ds,bs)):
        m=max(at)
        sd,sb=1,(2 if j%3==1 else 1)
        slopes=[(y-x,z-x) for x,y,z in zip(at,dt,bt)]
        assert all((d!=2 or h<=sd) and (b!=1 or k<=sb) for h,k in slopes)
        assert any(x==m and (d!=2 or h==sd) and (b!=1 or k==sb)
                   for x,(h,k) in zip(at,slopes)),(key,j)
        sig.append(m)
    out=[]
    for r,s in O:
        row=[None]*len(N)
        for j,(cs,sub) in enumerate(zip(terms((r,s,0,0)),subs*16)):
            for c,ix in zip(cs,sub):
                n=N.index(tuple(sum(V[i][t] for i in ix) for t in (0,1)))
                h=sig[j]-c-d-(b if n<4 else 2*b)
                row[n]=h if row[n] is None else min(row[n],h)
        assert None not in row
        out.append(row)
    return out

edge_txt=[]
for i,(r,s) in enumerate(O):
    row=[]
    for j,k in enumerate(orient(i)):
        invariant=["v=b","u=a","u+v=a+b","u-v=a-b"][j]
        m=["u+a","v+b","u-b","u+b"][j]
        change=["u-a","v-b","u-a","u-a"][j]
        delta=int([5-r,5-s,s,5-s][j] < [r,s,r,r][j])
        asc=f"(({m}>=0 and {change}>={delta}) or ({m}<=-1 and {change}<={delta-1}))"
        row.append([k,"[D,B] -> { [a,b] -> [u,v] : "+invariant+" and "+asc+" }"])
    edge_txt.append(row)
raw=json.dumps({"O":O,"N":N,"up":edge_txt,"sectors":[
    [k,length(top(k,*k[-2:]))-4*k[-2]-6*k[-1],certified_offsets(k)] for k in keys
]},separators=(",",":")).encode()
inp=json.loads(raw)
H={tuple(k):h for k,l,h in inp["sectors"]}
LC={tuple(k):l for k,l,h in inp["sectors"]}
edges=[[(k,op("reverse",read("map",s))) for k,s in row] for row in inp["up"]]
arc=Path(tempfile.mkdtemp(prefix="c2-direct-",dir="."))
(arc/"generator.py").write_bytes(Path(__file__).read_bytes())
packed=gzip.compress(raw,mtime=0)
(arc/"input.json.gz").write_bytes(packed)
print("Slope certificates:",len(keys)*48,"signature slots;",
      "compact solver input bytes:",len(raw),"gzip:",len(packed),
      "SHA256:",hashlib.sha256(raw).hexdigest(),
      "generator SHA256:",hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),flush=True)
print("Portable input (base64/gzip):",base64.b64encode(packed).decode(),flush=True)

def region(key,D="D",B="B"):
    d,b=key[-2:]
    return D+(">=2" if d==2 else "="+str(d))+" and "+B+(">=1" if b else "=0")
def hh(key,i,p="D+B",s="D+2B"):
    return ["("+((p if j<4 else s)+"%+d"%h)+")" for j,h in enumerate(H[key][i])]
def member(row): return " and ".join(x+"<="+h for x,h in zip(lhs,row))
def chord(h,j):
    X,Y,U,W,S,T,F,G,K=h
    if j==0:
        hi=[X,S+"-b",F+"+b"]; lo=["-"+Y,"-"+T+"-b","-"+G+"+b"]
        static=["b<="+U,"-b<="+W]
    elif j==1:
        hi=[U,S+"-a",G+"+a"]; lo=["-"+W,"-"+T+"-a","-"+F+"+a"]
        static=["a<="+X,"-a<="+Y]
    elif j==2:
        u="(a+b)"
        hi=[X,u+"+"+W,"floor(("+F+"+"+u+")/2)"]
        lo=["-"+Y,u+"-"+U,"-floor(("+G+"-"+u+")/2)"]
        static=[u+"<="+S,"-"+u+"<="+T]
    else:
        u="(a-b)"
        hi=[X,u+"+"+U,"floor(("+S+"+"+u+")/2)"]
        lo=["-"+Y,u+"-"+W,"-floor(("+T+"-"+u+")/2)"]
        static=[u+"<="+F,"-"+u+"<="+G]
    return hi,lo,static+["0<="+K]
def zero(key,i):
    I=st(region(key)+" and "+member(hh(key,i)))
    if empty(I): return I,I
    deg=pw("0",I)
    for j,k in enumerate(orient(i)):
        hi,lo,ss=chord(hh(key,k),j)
        active=op("intersect",I,st(" and ".join(ss)))
        if empty(active): continue
        hi=comb("min",[pw(e,active) for e in hi])
        lo=comb("max",[pw(e,active) for e in lo])
        count=co(op("max",op("add",op("sub",hi,lo),pw("1",active)),pw("0",active)))
        deg=co(op("union_add",deg,count))
    L=pw("4D+6B%+d"%LC[key],I)
    assert empty(op("lt_set",deg,L,out="set"))
    Z=co(op("eq_set",deg,L,out="set"))
    if i==key[0]:
        _,swap,sa,sb,_,_=key
        A,B=("B","D+B") if swap else ("D+B","B")
        assert empty(op("subtract",st(region(key)+f" and a={sa}*({A}) and b={sb}*({B})"),Z))
    return I,Z

# Full Bruhat relation, including unbounded separation. Here the chamber
# key belongs to z=(u,v), not to w. Thus x<=z is tested independently
# of the top and not by a sequence with a bounded number of reflections.
@ft.lru_cache(None)
def order(i,j):
    parts=[]
    for key in keys:
        if key[0]!=j: continue
        _,swap,sa,sb,_,_=key
        a,b=("u" if sa==1 else "(-u)"),("v" if sb==1 else "(-v)")
        p,m=(b,a) if swap else (a,b)
        reg=region(key,"("+p+"-"+m+")",m)
        parts.append("("+reg+" and "+member(hh(key,i,p,p+"+"+m))+")")
    return co(read("map","[D,B] -> { [a,b] -> [u,v] : "+" or ".join(parts)+" }"))

# Check the analytic ascent test against exact strong exchange, independently
# of ranks or chord inequalities, including every downward noncover.
def step(v,g):
    r,s,a,b=v
    return ((5-r,s,-1-a,b),(s,r,b,a),(r,5-s,a,-b))[g]
def down_test(rad):
    e=(1,2,0,0); vs=[e]; low={e:set()}; dist={e:0}; total=0
    for v in vs:
        l=dist[v]
        assert length(v)==l
        r,s,a,b=v
        analytic=set()
        for j,t in enumerate([2*a+(r>2),2*b+(s>2),a-b+(r>s),a+b+(r+s>5)]):
            for m in range(min(0,t),max(0,t)):
                analytic.add([(5-r,s,m-a,b),(r,5-s,a,m-b),
                              (s,r,m+b,a-m),(5-s,5-r,m-b,m-a)][j])
        assert analytic==low[v],v
        total+=len(analytic)
        if l==rad: continue
        for g in range(3):
            y=step(v,g)
            if y not in dist:
                dist[y]=l+1; vs.append(y); low[y]={v}|{step(z,g) for z in low[v]}
    return len(vs),total
print("Radius-40 elements and exact downward edges:",down_test(40),flush=True)

def direct(key):
    iz=[zero(key,i) for i in range(8)]
    Z=[z for _,z in iz]
    pos=[co(op("subtract",u,z)) for u,z in iz]
    det=[]
    for i,base in enumerate(Z):
        hits=st("false")
        if not empty(base):
            for j,rev in edges[i]:
                if not empty(pos[j]):
                    hit=op("intersect",base,op("apply",pos[j],rev))
                    if not empty(hit): hits=op("union",hits,hit)
        det.append(co(hits))
    # Redundant parameter guard: any zero below a positive has some last
    # zero before a positive along a saturated chain, hence this SAME top
    # has a detected zero. The guard merely discards impossible fibers.
    param=co(comb("union",[op("params",s) for s in det]))
    if empty(param): return False,0,None
    U=[co(op("intersect_params",op("subtract",z,d),param)) for z,d in zip(Z,det)]
    pos=[co(op("intersect_params",s,param)) for s in pos]
    n=0
    for i,x in enumerate(U):
        if empty(x): continue
        for j,z in enumerate(pos):
            if empty(z): continue
            n+=1
            XZ=call("map_from_domain_and_range","map",x,z)
            R=order(i,j)
            if not test("is_disjoint",XZ,R):
                both=op("wrap",op("intersect",XZ,R),out="set")
                sample=op("sample_point",both,out="point").text()
                return True,n,(i,j,sample)
    return True,n,None

start=time.monotonic(); stats=Counter(); pairs=0; witness=None
for idx,key in enumerate(reps,1):
    active,n,sample=direct(key)
    stats[(key[-2:],active)]+=1; pairs+=n
    if sample:
        witness=(key,sample)
        break
    if idx%12==0 or idx==1 or idx==len(reps):
        print("Direct:",idx,"/",len(reps),"nontrivial orientation-pair queries:",pairs,
              "seconds:",round(time.monotonic()-start,1),flush=True)
print("Result:",idx,"sectors;",sorted(stats.items()),"queries:",pairs,"model:",witness,
      "archive:",arc,flush=True)
```
