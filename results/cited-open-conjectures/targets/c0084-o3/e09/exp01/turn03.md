```python
import ctypes as C, ctypes.util, itertools as it, time, hashlib
from functools import lru_cache, reduce

# Self-contained: no files, imports, or solver state from earlier runs.
P = C.c_void_p
isl = C.CDLL(ctypes.util.find_library("isl"))
@lru_cache(None)
def fn(name, ret, args):
    f = getattr(isl, "isl_"+name)
    f.restype, f.argtypes = ret, list(args)
    return f
ctx = fn("ctx_alloc", P, ())()
class Obj:
    def __init__(self, t, p):
        if not p: raise RuntimeError("NULL from libisl: "+t)
        self.t,self.p=t,p
        self.free=fn(t+"_free",P,(P,))
    def __del__(self):
        if hasattr(self,"free"): self.free(self.p)
    def copy(self): return fn(self.t+"_copy",P,(P,))(self.p)
    def num(self,f):
        n=fn(self.t+"_"+f,C.c_int,(P,))(self.p)
        if n<0: raise RuntimeError(f)
        return n
def read(t,s):
    p=fn(t+"_read_from_str",P,(P,C.c_char_p))(ctx,s.encode())
    if not p: raise ValueError(s)
    return Obj(t,p)
def op(f,*args,out=None):
    t=args[0].t
    return Obj(out or t,fn(t+"_"+f,P,(P,)*len(args))(*(v.copy() for v in args)))
def st(s): return read("set","[D,B] -> { [a,b] : "+s+" }")
def pw(e,dom):
    u=read("pw_aff","[D,B] -> { [a,b] -> [("+e+")] }")
    return op("intersect_domain",u,dom)
def comb(f,seq): return reduce(lambda a,b:op(f,a,b),seq)

O=[(r,s) for r,s in it.product(range(1,5),repeat=2) if s not in (r,5-r)]
N=[(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1),(1,-1),(-1,1),(0,0)]
V=[(1,0),(0,1),(0,-1),(-1,0)]
def rank(r,s,a,b):
    R=(r,s,5-s,5-r)
    A=(a,b,-b,-a)
    out=[]
    for p,q in it.product(range(1,5),repeat=2):
        h=sorted((A[i]+(i+1<=p)-(R[i]<q) for i in range(4)),reverse=True)
        out.extend((h[0],sum(h[:2]),sum(h[:3])))
    return out
def rules(r,s):
    R=(r,s,5-s,5-r)
    rr=[[] for _ in N]
    for k,(p,q) in enumerate(it.product(range(1,5),repeat=2)):
        c=[int(i+1<=p)-int(R[i]<q) for i in range(4)]
        for j in (1,2,3):
            for I in it.combinations(range(4),j):
                n=tuple(sum(V[i][t] for i in I) for t in (0,1))
                rr[N.index(n)].append((3*k+j-1,sum(c[i] for i in I)))
    return rr
RR=[rules(*o) for o in O]
def top(key,D,B):
    oi,swap,sa,sb,_,_=key
    a,b=(B,B+D) if swap else (B+D,B)
    return (*O[oi],sa*a,sb*b)
@lru_cache(None)
def offs(key):
    d,b=key[-2:]
    sig=rank(*top(key,d,b))
    return [[min(sig[j]-h for j,h in row)-d-(b if i<4 else 2*b)
             for i,row in enumerate(ruleset)] for ruleset in RR]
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

# In each target orientation count every lattice point on the chord. The
# four chord invariants are b, a, a+b, a-b. The free coordinate is integral.
def chord(key,oj,j):
    X,Y,U,VV,S,T,F,G,K=hh(key,oj)
    if j==0:
        hi=[X,S+"-b",F+"+b"]; lo=["-"+Y,"-"+T+"-b","-"+G+"+b"]
        static=["b<="+U,"-b<="+VV]
    elif j==1:
        hi=[U,S+"-a",G+"+a"]; lo=["-"+VV,"-"+T+"-a","-"+F+"+a"]
        static=["a<="+X,"-a<="+Y]
    elif j==2:
        # x+y=a+b; enumerate x.
        u="(a+b)"
        hi=[X,u+"+"+VV,"floor(("+F+"+"+u+")/2)"]
        lo=["-"+Y,u+"-"+U,"-floor(("+G+"-"+u+")/2)"]
        static=[u+"<="+S,"-"+u+"<="+T]
    else:
        # x-y=a-b; enumerate x.
        u="(a-b)"
        hi=[X,u+"+"+U,"floor(("+S+"+"+u+")/2)"]
        lo=["-"+Y,u+"-"+VV,"-floor(("+T+"-"+u+")/2)"]
        static=[u+"<="+F,"-"+u+"<="+G]
    return hi,lo,static+["0<="+K]

def zero(key,oi):
    I=dom(key,oi)
    if I.num("is_empty"): return I,I,[]
    deg=pw("0",I)
    r,s=O[oi]
    diag=[]
    for j,o in enumerate([(5-r,s),(r,5-s),(s,r),(5-s,5-r)]):
        hi,lo,ss=chord(key,O.index(o),j)
        active=op("intersect",I,st(" and ".join(ss)))
        if active.num("is_empty"):
            diag.append(0)
            continue
        H=comb("min",[pw(e,active) for e in hi])
        L=comb("max",[pw(e,active) for e in lo])
        count=op("coalesce",op("max",op("add",op("sub",H,L),pw("1",active)),pw("0",active)))
        diag.append(count.num("n_piece"))
        deg=op("coalesce",op("union_add",deg,count))
    d,b=key[-2:]
    ell=length(top(key,d,b))
    L=pw("4D+6B%+d"%(ell-4*d-6*b),I)
    Z=op("coalesce",op("eq_set",deg,L,out="set"))
    assert op("lt_set",deg,L,out="set").num("is_empty")
    return I,Z,diag+[deg.num("n_piece")]

# Solver-input fingerprint independent of the hash seed and the filesystem.
keys=list(it.product(range(8),range(2),(-1,1),(-1,1),range(3),range(2)))
print("Rank-offset fingerprint:",hashlib.sha256(repr([offs(k) for k in keys]).encode()).hexdigest(),flush=True)
start=time.monotonic()
for key in [(0,0,1,1,0,0),(0,0,1,1,2,0),(3,1,1,-1,1,1),
            (0,0,1,1,2,1),(5,1,-1,1,2,1)]:
    for oi in [key[0],(key[0]+3)%8]:
        t=time.monotonic()
        I,Z,diag=zero(key,oi)
        print("top sector, base orientation:",key,oi,"chord and degree pieces:",diag,
              "zero basic sets:",Z.num("n_basic_set"),"s:",round(time.monotonic()-t,3),flush=True)
        if time.monotonic()-start>110: break
    if time.monotonic()-start>110: break
```
