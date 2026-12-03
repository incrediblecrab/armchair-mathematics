```python
from pathlib import Path
import hashlib, runpy, sys

work = Path("/home/runner/work/_temp/w/folded-c2-3slnfdxo")
sys.path.insert(0, str(work))
src = r'''
import ctypes as C, ctypes.util, functools, itertools, json, time
from pathlib import Path
from folded import O, OI, N, mirrors, top

ROOT = Path(__file__).resolve().parent
T = {tuple(k):h for k,h in json.loads((ROOT/"rank-templates.json").read_text())["templates"]}
lib = C.CDLL(ctypes.util.find_library("isl"))
P = C.c_void_p
@functools.lru_cache(None)
def fn(name, ret, args):
    f = getattr(lib,"isl_"+name)
    f.restype, f.argtypes = ret, list(args)
    return f
ctx = fn("ctx_alloc",P,())()
class Obj:
    def __init__(self,tp,p):
        if not p:
            raise RuntimeError("libisl returned NULL: "+tp)
        self.tp,self.p = tp,p
        self.free = fn(tp+"_free",P,(P,))
    def __del__(self):
        if hasattr(self,"free"):
            self.free(self.p)
    def copy(self):
        return fn(self.tp+"_copy",P,(P,))(self.p)
    def num(self,s):
        k = fn(self.tp+"_"+s,C.c_int,(P,))(self.p)
        if k<0: raise RuntimeError(s)
        return k
    def text(self):
        z = fn(self.tp+"_to_str",P,(P,))(self.p)
        if not z: raise RuntimeError("to_str")
        try: return C.string_at(z).decode()
        finally: cfree(z)
cfree = C.CDLL(None).free
cfree.argtypes,cfree.restype = [P],None
def read(tp,s):
    p = fn(tp+"_read_from_str",P,(P,C.c_char_p))(ctx,s.encode())
    if not p: raise ValueError(s)
    return Obj(tp,p)
def op(f,*args,out=None):
    tp = args[0].tp
    fun = fn(tp+"_"+f,P,(P,)*len(args))
    return Obj(out or tp, fun(*(x.copy() for x in args)))
def set2(cond):
    return read("set","[D,B] -> { [a,b] : "+cond+" }")
def pw(expr,dom):
    u = read("pw_aff","[D,B] -> { [a,b] -> [("+expr+")] }")
    return op("intersect_domain",u,dom)
def comb(f,seq):
    return functools.reduce(lambda p,q:op(f,p,q),seq)
def plus(*es):
    return "("+" + ".join("("+str(e)+")" for e in es)+")"
def neg(e):
    return "-("+str(e)+")"
def mul(n,e):
    if n==0: return "0"
    if n==1: return str(e)
    if n==-1: return neg(e)
    return str(n)+"*("+str(e)+")"
def floorq(e,n):
    return e if n==1 else "floor(("+e+")/"+str(n)+")"
def params(key):
    d,b=key[-2:]
    return ("D >= 2" if d==2 else "D = "+str(d))+" and "+("B >= 1" if b else "B = 0")
def abtop(key):
    _,swap,sa,sb,_,_ = key
    A,B = ("B","D+B") if swap else ("D+B","B")
    return mul(sa,A),mul(sb,B)
def bounds_expr(key,oi):
    return [plus("D+B" if i<4 else "D+2B",h) for i,h in enumerate(T[key][oi])]
def dot(n,a,b):
    return plus(mul(n[0],a),mul(n[1],b))
def membership(key,oi,a="a",b="b"):
    return " and ".join(dot(n,a,b)+" <= "+h for n,h in zip(N,bounds_expr(key,oi)))
def numeric_degree(key,D,B,v):
    ans=0
    for o,c,s in mirrors(v):
        hi,lo,good=[],[],True
        for i,((nx,ny),h) in enumerate(zip(N,T[key][OI[o]])):
            h+= D+(B if i<4 else 2*B)-nx*c[0]-ny*c[1]
            t=nx*s[0]+ny*s[1]
            if t>0: hi.append(h//t)
            elif t<0: lo.append(-(h//-t))
            elif h<0: good=False
        if good: ans+=max(0,min(hi)-max(lo)+1)
    return ans
def folded_length(v):
    r,s,a,b=v
    return abs(2*a+(r>2))+abs(2*b+(s>2))+abs(a-b+(r>s))+abs(a+b+(r+s>5))
def topdeg(key):
    d,b=key[-2:]
    v=top(*key)
    l=numeric_degree(key,d,b,v)
    assert l==folded_length(v)
    # Each absolute value in folded_length has fixed weak sign in this sector.
    return plus("4D+6B",l-4*d-6*b)
def mirrorrows(oi,a="a",b="b"):
    r,s=O[oi]
    return [(OI[5-r,s],(neg(a),b),(1,0)),
            (OI[r,5-s],(a,neg(b)),(0,1)),
            (OI[s,r],(b,a),(1,-1)),
            (OI[5-s,5-r],(neg(b),neg(a)),(1,1))]

def zero(key,oi):
    dom = set2(params(key)+" and "+membership(key,oi))
    if dom.num("is_empty"): return dom,dom,[]
    z = pw("0",dom)
    degree = z
    pieces=[]
    for oj,c,s in mirrorrows(oi):
        hi,lo,static=[],[],[]
        for n,h in zip(N,bounds_expr(key,oj)):
            G=plus(h,neg(dot(n,*c)))
            t=sum(x*y for x,y in zip(n,s))
            if t>0: hi.append(floorq(G,t))
            elif t<0: lo.append(neg(floorq(G,-t)))
            else: static.append(G+" >= 0")
        active=op("intersect",dom,set2(" and ".join(static)))
        if active.num("is_empty"):
            pieces.append(0)
            continue
        H=comb("min",[pw(e,active) for e in hi])
        L=comb("max",[pw(e,active) for e in lo])
        count=op("max",op("add",op("sub",H,L),pw("1",active)),pw("0",active))
        count=op("coalesce",count)
        pieces.append(count.num("n_piece"))
        degree=op("coalesce",op("union_add",degree,count))
    Z=op("coalesce",op("eq_set",degree,pw(topdeg(key),dom),out="set"))
    if oi==key[0]:
        A,B=abtop(key)
        tops=set2(params(key)+" and a="+A+" and b="+B)
        assert op("subtract",tops,Z).num("is_empty"),("degree at top",key)
    return dom,Z,pieces+[degree.num("n_piece")]

if __name__=="__main__":
    start=time.monotonic()
    for key in [(0,0,1,1,0,0),(0,0,1,1,2,0),(0,0,1,1,2,1),
                (5,1,-1,1,2,1),(3,1,1,-1,1,1)]:
        for oi in [key[0],(key[0]+3)%8]:
            t=time.monotonic()
            I,Z,p=zero(key,oi)
            print("sector,orientation",key,oi,"direction/degree pieces",p,
                  "I,Z basic sets",I.num("n_basic_set"),Z.num("n_basic_set"),
                  "seconds",round(time.monotonic()-t,3),flush=True)
            if time.monotonic()-start>140: break
        if time.monotonic()-start>140: break
'''
p = work/"presburger.py"
p.write_text(src)
print("Presburger generator:", p, hashlib.sha256(p.read_bytes()).hexdigest(), flush=True)
runpy.run_path(str(p), run_name="__main__")
```
