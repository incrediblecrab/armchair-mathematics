```python
import base64, ctypes as ct, ctypes.util as cu, json, time, zlib
from itertools import accumulate
from math import prod
from collections import Counter
from importlib.util import find_spec
from multiprocessing import get_context
import sympy as S

blob = """c-nPWZLT9J47|(x4N`1qlI&GR?<A|e`{ECb4IV|Bd8yDC+f~)(-yg)*e*XFMr#_{QQn6GhqX3pq>A!{HUa&yv6TvbRLxS4``ds}na2QrmK>GI9^>ZTuy9IJ_D1c(~R|SX0o`?k>?mSi3eJphC8XL-Me&&D3pVz|Z;g@_S^x_8^Z%7+}U`-w*oc<7yo}@Js0SUtUS4G~1o{H$;O*YzQ7~t)3p&;QaxcI=QWQcw|G0l5nQqHvw<>(dt*)il(8-uNA0H09XNv={7IBexcyQS`u?3|+%btgI2;rB_U3)&^=kB43oh51)MvEhq=_3havWYe&n=qxBb_|<LdWOg0DzvTxT8u5F15{5qsnV*cz&&^u`zapIz)P;2{<~|v7!OCzzsKhl0J(nA=h_t1Jy(lL(6`zcX&)Fpb#|D*o6m@<Jks7CRv*fi%vLb;%)u-sOmE*>ClHyZm$%Q8K->++<(B!#jB4{l7BauZ3yCzSOGRO3Z3AAquTo8U_{FCE)Hf+?>feOtX5GVdnG^T39MO6xc2`wv%{~9d`{A64m87;?2%fbARgE;3UP~CW2?>f;zV01QH!TauZUat7zyle;J$hfg~nKA!>%;L70Uc35H-<US_!mJ90ji8dvKdXX)S_Oz$i@NEFZdfD25a-024D+v<nlMol6C~Ix1Rpi!Y#&|1>AQbIuB`?<)F1@MgW&9SeR(O>Zql=%Icdub@_jknZhdH#wm!5}S|18io%eKaavaoA$xC;2Pr=YV!(8{O_rjyiflLtWEnp{^p3?`d@s8S{jPpYZ6bOE~FnMkJu7kZe7?%dWw^<EqC4En<v8C47w1ss<!>rq_%yJd=F7a47M}{7Rgw!t~^-C?PBV<I+wcou|(Uv-SOP&0ix$~SO%$>m-q?#s(X2Pu7GRJP2W4~{Am2+I?{JqT?+!$elgqtjuHM_|o4iZs!GDw_~cnX|z1pdX&ZsY6GVZl7EUUSGuoiE5D2*~FMakN-|_$~G5jj07QwP2<T%ym(R=fOgIs+NAM<#koSMv;CFDEdxMXzl%*s5-5BQ<WF<xCDFbWw;-+Fi>?aTH{4)!gRbius9tzsTSYb9Q{Y8iIHid-xG)HIBu%rIdZIvnckyDg1(Et#P#!L#_#g*;?f&jxCZHMt>4(vN<Xo%Zrqw;)kIOPyIxB`ysmZiycOyNaB1=Y<5h8_>TQWo^#&LQ9|!}Ay{ukwY7zDIOnv><8HfjazL5)lRAgWt{onsO4`f^"""
facets = json.loads(zlib.decompress(base64.b85decode(blob)))
libs = {n:cu.find_library(n) for n in ("isl","normaliz","z3","cddgmp")}
print("Exact arithmetic backends:", libs, {n:find_spec(n) is not None for n in ("islpy","z3","cdd","ppl")}, flush=True)

def dot(r,g):
    return sum(a*b for a,b in zip(r,g))

def lattice(label):
    return (5,*list(accumulate(map(int,label)))[:-1],-2,-4,-6,-8)

def units(A,w):
    # The balance lattice has squarefree index 10. A primitive ambient
    # row vanishes mod p on it iff it belongs to the span of w mod p.
    return [prod(p for p in (2,5) if any(all((a-k*b)%p==0 for a,b in zip(r,w))
                                          for k in range(p))) for r in A]

def integral_solution(A,b,w):
    v = S.linsolve((S.Matrix(A),S.Matrix(b)))
    if not v:
        return None
    x, = v
    if all(t.is_Integer for t in x) and dot(w,x)%10==0:
        return tuple(map(int,x))

for label,A in facets.items():
    w = lattice(label)
    u = units(A,w)
    print(label, "facet units",sorted(Counter(u).items()),"common distance-one point",integral_solution(A,u,w), flush=True)

def peel(label,pipe):
    # At height one, x is reducible iff x belongs to y+C for a
    # strictly smaller interior lattice point y. Lex order extends
    # this order because all gap coordinates of C are nonnegative.
    A,w = facets[label],lattice(label)
    u = units(A,w)
    sh = ct.CDLL(libs["isl"])
    P,I,B,L = ct.c_void_p,ct.c_int,ct.c_char_p,ct.c_long
    def fn(name,ret,*args):
        f=getattr(sh,"isl_"+name)
        f.restype=ret
        f.argtypes=list(args)
        return f
    ctx=fn("ctx_alloc",P)()
    read=fn("set_read_from_str",P,P,B)
    copy=fn("set_copy",P,P)
    lexmin=fn("set_lexmin",P,P)
    sample=fn("set_sample_point",P,P)
    coord=fn("point_get_coordinate_val",P,P,I,I)
    num=fn("val_get_num_si",L,P)
    vf=fn("val_free",P,P)
    pf=fn("point_free",P,P)
    empty=fn("set_is_empty",I,P)
    subtract=fn("set_subtract",P,P,P)
    coalesce=fn("set_coalesce",P,P)
    pieces=fn("set_n_basic_set",I,P)
    names=[f"x{i}" for i in range(8)]
    def lin(r):
        return "("+(" + ".join(f"{a}*{n}" for a,n in zip(r,names) if a) or "0")+")"
    forms=list(map(lin,A))
    def region(rhs,balanced):
        cond=[f"{f} >= {h}" for f,h in zip(forms,rhs)]
        if balanced:
            cond.append(f"{lin(w)} mod 10 = 0")
        s="{ ["+",".join(names)+"] : "+" and ".join(cond)+" }"
        ptr=read(ctx,s.encode())
        assert ptr,s
        return ptr
    rem=region(u,True)
    n=0
    while True:
        e=empty(rem)
        assert e in (0,1)
        if e:
            pipe.send(("complete",n))
            return
        best=lexmin(copy(rem))
        assert best
        p=sample(best)
        assert p
        g=[]
        for i in range(8):
            v=coord(p,3,i)
            assert v
            g.append(num(v))
            vf(v)
        pf(p)
        vals=[dot(r,g) for r in A]
        assert dot(w,g)%10==0 and all(v>=b for v,b in zip(vals,u))
        n+=1
        pipe.send(("point",g))
        rem=subtract(rem,region(vals,False))
        assert rem
        if n%8==0:
            rem=coalesce(rem)
            assert rem
            pipe.send(("pieces",pieces(rem)))

if libs["isl"]:
    results={}
    for label in sorted(facets):
        cx=get_context("fork")
        a,b=cx.Pipe(duplex=False)
        proc=cx.Process(target=peel,args=(label,b))
        proc.start()
        b.close()
        deadline=time.monotonic()+34
        pts=[]
        status="time slice"
        lastsize=None
        while time.monotonic()<deadline:
            if a.poll(min(.25,max(0,deadline-time.monotonic()))):
                try:
                    tag,val=a.recv()
                except EOFError:
                    break
                if tag=="point":
                    pts.append(val)
                elif tag=="pieces":
                    lastsize=val
                else:
                    assert val==len(pts)
                    status="complete"
                    break
            elif not proc.is_alive():
                break
        if proc.is_alive():
            proc.terminate()
        proc.join()
        a.close()
        assert len(set(map(tuple,pts)))==len(pts)
        results[label]=pts
        print(label,status,"height-one minima",len(pts),"first three",pts[:3],
              "last residual piece count",lastsize,flush=True)
    data=json.dumps(results,separators=(',',':')).encode()
    print("Height-one minima (exact even for partial lists):",base64.b85encode(zlib.compress(data,9)).decode())
```
