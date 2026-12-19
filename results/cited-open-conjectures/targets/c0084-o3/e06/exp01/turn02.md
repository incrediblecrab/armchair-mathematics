```python
from pathlib import Path
import sys
work = Path("/tmp/lookup_g2_i15bsli5")
sys.path.insert(0,str(work))
from g2base import *

extra = '''
from collections import deque, Counter
from itertools import product

def inv(g):
    a,b,c,d,p,q=g
    D=a*d-b*c
    A,B,C,D0=D*d,-D*b,-D*c,D*a
    return (A,B,C,D0,-A*p-B*q,-C*p-D0*q)
def reduced(g):
    out=[]
    while g!=E:
        for i,s in enumerate(S):
            h=mul(s,g)
            if length(h)<length(g):
                g=h; out.append(str(i)); break
        else: raise AssertionError(g)
    return "".join(out)
def tr(p,q): return (1,0,0,1,p,q)
P,Q=(reduced(tr(1,0)),reduced(tr(0,1)))
F=[E]
for f in F:
    for s in S[1:]:
        h=mul(f,s)
        if h not in F: F.append(h)
assert len(F)==12
def floors(g):
    X,Y=point(g)
    return tuple((a*X+b*Y)//12 for a,b in roots)
def status(g):
    return tuple((n>0)-(n<0) for n in floors(g))
def macro(sig,j,word):
    # Right descents of the inverse remainder. A step changes one floor
    # by +/-1; it is a descent iff it moves that floor toward zero.
    h=F[j]
    for s in word:
        v=mul(h,S[int(s)])
        delta=tuple(b-a for a,b in zip(floors(h),floors(v)))
        assert sum(map(abs,delta))==1
        if sum(d*k for d,k in zip(delta,sig))==-1: h=v
    return F.index(h[:4]+(0,0)),h[4],h[5]
def enc(w):
    f=next(f for f in F if min(point(mul(inv(f),w)))>0)
    u=mul(inv(f),w); A,B=u[4:]; g=u[:4]+(0,0)
    i,j=min(1,A),min(1,B)
    assert i>=0 and j>=0
    R=reduced(mul(tr(i,j),g))
    a,b=A-i,B-j
    word=reduced(f)+P*a+Q*b+R
    assert elem(word)==w and len(word)==length(w)
    return reduced(f),a,b,R
'''
(work/"extra.py").write_text("from g2base import *\n"+extra)
exec(extra)
print("translation blocks:",P,Q,"near-miss template:",enc(elem("01212"*9+"1")))
sigs={status(mul(tr(p,q),h)) for p,q in product(range(-10,11),repeat=2) for h in F}
print("sampled sign patterns:",len(sigs),Counter(s.count(0) for s in sigs))
for word in (P,Q):
    hist=Counter(); periods=set(); drift=Counter()
    for sig,j in product(sigs,range(12)):
        seen={}
        t=0; p=q=0
        while j not in seen:
            seen[j]=t,p,q
            j,dp,dq=macro(sig,j,word)
            p+=dp;q+=dq;t+=1
        T,U,V=seen[j]
        hist[T,t-T]+=1;periods.add(t-T); drift[p-U,q-V]+=1
    print(word,"(transient,period):",sorted(hist.items()),"cycle shifts:",sorted(drift))

import ctypes, ctypes.util
isl = '''
import ctypes as C, ctypes.util
L=C.CDLL(ctypes.util.find_library("isl"))
P0=C.c_void_p
def fn(name,restype,*argtypes):
    f=getattr(L,"isl_"+name)
    f.argtypes=argtypes;f.restype=restype
    return f
ctx=fn("ctx_alloc",P0)()
fn("options_set_on_error",C.c_int,P0,C.c_int)(ctx,1)
def read(kind,text):
    v=fn(kind+"_read_from_str",P0,P0,C.c_char_p)(ctx,text.encode())
    if not v: raise ValueError(text)
    return v
def call(name,*p):
    v=fn(name,P0,*([P0]*len(p)))(*p)
    if not v: raise RuntimeError(name)
    return v
def test(name,*p):
    r=fn(name,C.c_int,*([P0]*len(p)))(*p)
    if r<0: raise RuntimeError(name)
    return bool(r)
def stat(name,p):
    return fn(name,C.c_int,P0)(p)
def dump(kind,p):
    v=fn(kind+"_to_str",P0,P0)(p)
    if not v: raise RuntimeError(kind)
    s=C.string_at(v).decode()
    libc=C.CDLL(None);libc.free.argtypes=[P0];libc.free(v)
    return s
def free(kind,p): fn(kind+"_free",P0,P0)(p)
'''
(work/"islcore.py").write_text(isl)
exec(isl)
a=read("map","{ [x,y] -> [u,v] : u=x+1 and v=y }")
b=call("map_apply_range",call("map_copy",a),a)
print("isl composition:",dump("map",b))
free("map",b)
```
