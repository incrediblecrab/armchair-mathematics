```python
import base64, ctypes as C, ctypes.util, functools, gzip, hashlib, itertools as it
import json, os, sys, tempfile, time
from pathlib import Path
from collections import Counter

# Replay with C2_START=i to resume at canonical sector i. No earlier file needed.
P = C.c_void_p
lib = C.CDLL(ctypes.util.find_library("isl"))
@functools.lru_cache(None)
def fn(name, ret, args):
    f = getattr(lib, "isl_"+name)
    f.argtypes, f.restype = list(args), ret
    return f
ctx = fn("ctx_alloc", P, ())()
free = C.CDLL(None).free
free.argtypes, free.restype = [P], None
class Obj:
    def __init__(self, t, p):
        if not p: raise RuntimeError("NULL from libisl: "+t)
        self.t,self.p,self.free = t,p,fn(t+"_free",P,(P,))
    def __del__(self):
        if hasattr(self,"free"): self.free(self.p)
    def copy(self): return fn(self.t+"_copy",P,(P,))(self.p)
    def empty(self):
        n = fn(self.t+"_is_empty",C.c_int,(P,))(self.p)
        if n<0: raise RuntimeError("is_empty")
        return bool(n)
    def text(self):
        p=fn(self.t+"_to_str",P,(P,))(self.p)
        if not p: raise RuntimeError("to_str")
        try: return C.string_at(p).decode()
        finally: free(p)
def read(t,s):
    p=fn(t+"_read_from_str",P,(P,C.c_char_p))(ctx,s.encode())
    if not p: raise ValueError(s)
    return Obj(t,p)
def op(f,*aa,out=None):
    t=aa[0].t
    return Obj(out or t,fn(t+"_"+f,P,(P,)*len(aa))(*(a.copy() for a in aa)))
def co(a): return op("coalesce",a)
def st(s): return read("set","[D,B] -> { [a,b] : "+s+" }")
def pw(s,I):
    return op("intersect_domain",read("pw_aff","[D,B] -> { [a,b] -> [("+s+")] }"),I)
def comb(f,seq): return functools.reduce(lambda a,b:op(f,a,b),seq)

O=[(r,s) for r,s in it.product(range(1,5),repeat=2) if s not in (r,5-r)]
N=[(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1),(1,-1),(-1,1),(0,0)]
V=[(1,0),(0,1),(0,-1),(-1,0)]
def rank(r,s,a,b):
    R=(r,s,5-s,5-r); A=(a,b,-b,-a); out=[]
    for p,q in it.product(range(1,5),repeat=2):
        h=sorted((A[i]+(i+1<=p)-(R[i]<q) for i in range(4)),reverse=True)
        out.extend([h[0],sum(h[:2]),sum(h[:3])])
    return out
def rules(r,s):
    R=(r,s,5-s,5-r); rr=[[] for n in N]
    for k,(p,q) in enumerate(it.product(range(1,5),repeat=2)):
        c=[int(i+1<=p)-int(R[i]<q) for i in range(4)]
        for j in (1,2,3):
            for ix in it.combinations(range(4),j):
                n=tuple(sum(V[i][t] for i in ix) for t in (0,1))
                rr[N.index(n)].append((3*k+j-1,sum(c[i] for i in ix)))
    return rr
RR=[rules(*o) for o in O]
def top(key,D,B):
    oi,swap,sa,sb,_,_=key
    a,b=(B,B+D) if swap else (B+D,B)
    return (*O[oi],sa*a,sb*b)
@functools.lru_cache(None)
def offs(key):
    d,b=key[-2:]; sig=rank(*top(key,d,b))
    return [[min(sig[j]-h for j,h in row)-d-(b if i<4 else 2*b)
             for i,row in enumerate(rs)] for rs in RR]
def length(v):
    r,s,a,b=v
    return abs(2*a+(r>2))+abs(2*b+(s>2))+abs(a-b+(r>s))+abs(a+b+(r+s>5))
def sector(key):
    d,b=key[-2:]
    return ("D>=2" if d==2 else "D="+str(d))+" and "+("B>=1" if b else "B=0")
def hh(key,oi):
    return ["(D+%dB%+d)"%(1 if i<4 else 2,c) for i,c in enumerate(offs(key)[oi])]
def dom(key,oi):
    lhs=["a","-a","b","-b","a+b","-a-b","a-b","b-a","0"]
    return st(sector(key)+" and "+" and ".join(x+"<="+h for x,h in zip(lhs,hh(key,oi))))
def chord(key,oj,j):
    X,Y,U,VV,S,T,F,G,K=hh(key,oj)
    if j==0:
        hi=[X,S+"-b",F+"+b"]; lo=["-"+Y,"-"+T+"-b","-"+G+"+b"]
        static=["b<="+U,"-b<="+VV]
    elif j==1:
        hi=[U,S+"-a",G+"+a"]; lo=["-"+VV,"-"+T+"-a","-"+F+"+a"]
        static=["a<="+X,"-a<="+Y]
    elif j==2:
        u="(a+b)"
        hi=[X,u+"+"+VV,"floor(("+F+"+"+u+")/2)"]
        lo=["-"+Y,u+"-"+U,"-floor(("+G+"-"+u+")/2)"]
        static=[u+"<="+S,"-"+u+"<="+T]
    else:
        u="(a-b)"
        hi=[X,u+"+"+U,"floor(("+S+"+"+u+")/2)"]
        lo=["-"+Y,u+"-"+VV,"-floor(("+T+"-"+u+")/2)"]
        static=[u+"<="+F,"-"+u+"<="+G]
    return hi,lo,static+["0<="+K]

def orient(i):
    r,s=O[i]
    return [O.index(o) for o in [(5-r,s),(r,5-s),(s,r),(5-s,5-r)]]
def zero(key,i):
    I=dom(key,i)
    if I.empty(): return I,I
    deg=pw("0",I)
    for j,k in enumerate(orient(i)):
        hi,lo,ss=chord(key,k,j)
        active=op("intersect",I,st(" and ".join(ss)))
        if active.empty(): continue
        H=comb("min",[pw(e,active) for e in hi])
        L=comb("max",[pw(e,active) for e in lo])
        count=co(op("max",op("add",op("sub",H,L),pw("1",active)),pw("0",active)))
        deg=co(op("union_add",deg,count))
    d,b=key[-2:]
    ell=length(top(key,d,b))
    L=pw("4D+6B%+d"%(ell-4*d-6*b),I)
    Z=co(op("eq_set",deg,L,out="set"))
    assert op("lt_set",deg,L,out="set").empty()
    if i==key[0]:
        _,swap,sa,sb,_,_=key
        A,B=("B","D+B") if swap else ("D+B","B")
        toppts=st(sector(key)+f" and a={sa}*({A}) and b={sb}*({B})")
        assert op("subtract",toppts,Z).empty(),("degree at top",key)
    return I,Z

# A periodic transposition of positions i and j+4m (1<=i<j<=4) is
# upward iff j+4m-i and w(j)+4m-w(i) have the same sign. For the
# paired transpositions of a folded mirror, both tests coincide.
edges=[]; edge_strings=[]
for i,(r,s) in enumerate(O):
    row=[]; strings=[]
    for j,k in enumerate(orient(i)):
        invariant=["v=b","u=a","u+v=a+b","u-v=a-b"][j]
        m=["u+a","v+b","u-b","u+b"][j]
        change=["u-a","v-b","u-a","u-a"][j]
        delta=int([5-r,5-s,s,5-s][j] < [r,s,r,r][j])
        asc=f"(({m}>=0 and {change}>={delta}) or ({m}<=-1 and {change}<={delta-1}))"
        txt="[D,B] -> { [a,b] -> [u,v] : "+invariant+" and "+asc+" }"
        row.append((k,op("reverse",read("map",txt))))
        strings.append([k,txt])
    edges.append(row); edge_strings.append(strings)

def key_of(v):
    r,s,a,b=v
    return (O.index((r,s)),int(abs(a)<abs(b)),1 if a>=0 else -1,1 if b>=0 else -1,
            min(2,abs(abs(a)-abs(b))),min(1,abs(a),abs(b)))
def inv(v):
    r,s,a,b=v; R=(r,s,5-s,5-r); A=(a,b,-b,-a)
    i,j=R.index(1),R.index(2)
    return (i+1,j+1,-A[i],-A[j])
def inverse_key(key):
    # Inversion permutes/signs the two translations without shifting them.
    d,b=key[-2:]
    return key_of(inv(top(key,d,b)))
allkeys={key_of(top(k,*k[-2:])) for k in it.product(range(8),range(2),(-1,1),(-1,1),range(3),range(2))}
assert all(inverse_key(k) in allkeys and inverse_key(inverse_key(k))==k for k in allkeys)
keys=sorted({min(k,inverse_key(k)) for k in allkeys},key=lambda k:(-k[-2],-k[-1],k))

def pred_in(bases,targets):
    out=[]
    for i,base in enumerate(bases):
        found=st("false")
        if not base.empty():
            for j,rev in edges[i]:
                if targets[j].empty(): continue
                pre=op("apply",targets[j],rev)
                hit=op("intersect",base,pre)
                if not hit.empty(): found=op("union",found,hit)
        out.append(co(found))
    return out

# Existential failure has an equivalent two-edge formula:
# Z = zeros, D0 = Z intersect pre_up(P), U = Z\D0.  On any saturated
# chain from U to P, the first vertex outside U must belong to D0.
# Conversely U -> D0 -> P gives x<=z and no positive neighbor at x.
# Neither preimage here has any bound on the length rise.
def solve(key):
    IZ=[zero(key,i) for i in range(8)]
    I,Z=map(list,zip(*IZ))
    pos=[co(op("subtract",u,z)) for u,z in IZ]
    det=pred_in(Z,pos)
    und=[co(op("subtract",z,d)) for z,d in zip(Z,det)]
    bad=pred_in(und,det)
    data={"key":key,"offsets":offs(key),"interval":[u.text() for u in I],
          "zero":[u.text() for u in Z],"detected":[u.text() for u in det],
          "bad":[u.text() for u in bad]}
    samples=[(i,op("sample_point",s,out="point").text()) for i,s in enumerate(bad) if not s.empty()]
    return data,any(not u.empty() for u in det),samples

start=int(os.environ.get("C2_START","0"))
end=min(len(keys),int(os.environ.get("C2_STOP",str(len(keys)))))
budget=float(os.environ.get("C2_TIME","242"))
directory=Path(tempfile.mkdtemp(prefix="folded-c2-exact-",dir="."))
source=Path(__file__).read_bytes()
(directory/"query_generator.py").write_bytes(source)
digest=hashlib.sha256()
def record(f,o):
    s=json.dumps(o,separators=(",",":")).encode()+b"\n"
    f.write(s); digest.update(s)
print("Normalized sectors",len(allkeys),"inversion representatives",len(keys),
      "ordered counts",sorted(Counter(k[-2:] for k in keys).items()),
      "generator",hashlib.sha256(source).hexdigest(),flush=True)
t=time.monotonic(); n=start; stats=Counter(); witness=None
with gzip.open(directory/"isl-inputs.jsonl.gz","wb") as file:
    record(file,{"orientations":O,"normals":N,"upward_maps":edge_strings,"keys":keys})
    while n<end and time.monotonic()-t<budget:
        key=keys[n]
        data,detect,samples=solve(key)
        record(file,data)
        stats[(key[-2:],detect)]+=1
        n+=1
        if samples:
            witness=(key,samples)
            break
        if n==start+1 or n%8==0 or n==end:
            print("Finished [",start,",",n,") elapsed",round(time.monotonic()-t,1),
                  "last",key,"detected nonempty",detect,flush=True)
print("Finished range",start,n,"of",len(keys),"sector/detection counts",sorted(stats.items()),
      "failure samples",witness,"inputs SHA256 (uncompressed)",digest.hexdigest(),
      "archive",directory,flush=True)
if n<len(keys) and witness is None:
    print("Resume index:",n,"; gzip/base64 generator for stateless replay:",
          base64.b64encode(gzip.compress(source,mtime=0)).decode(),flush=True)
```
