```python
import ctypes as ct
import ctypes.util
import itertools
import multiprocessing as mp
import time
from collections import Counter

libs={n:ctypes.util.find_library(n) for n in ("isl","polylib","flint","primal","cddgmp","z3")}
print("Vertex-enumeration libraries:",libs,flush=True)
E=[(i,(i+1)%5) for i in range(5)]+[(i,a) for a in (5,6) for i in range(5)]
ei={tuple(sorted(e)):i for i,e in enumerate(E)}
C=set()
for h in range(3,8):
    for S in itertools.combinations(range(7),h):
        for p in itertools.permutations(S[1:]):
            if p[0]>p[-1]:continue
            t=(S[0],)+p
            es=[tuple(sorted((t[j-1],t[j]))) for j in range(h)]
            if all(e in ei for e in es):C.add(sum(1<<ei[e] for e in es))
assert len(C)==151

# Rather than treating every large k separately, use the continuous relaxation
# P_o={(L,g): L_i>=2-o_i, g>=7, L(C)>=g for each signed odd cycle}.
# Branch-palette feasibility is convex in (L,g) with q=g-2 and k=(g-3)/2.
# Recession directions are harmless: (unit edge,0), or (B,1) for a minimal
# signed conflict set B. The latter adds half a column and half its complement.
# Try exact vertex enumeration, streaming a few vertices before setting a limit.
def pilot(o,limit):
    lib=ct.CDLL(libs["isl"])
    P=ct.c_void_p
    def fun(n,r,*a):
        f=getattr(lib,n); f.restype=r; f.argtypes=list(a);return f
    alloc=fun("isl_ctx_alloc",P)
    read=fun("isl_basic_set_read_from_str",P,P,ct.c_char_p)
    comp=fun("isl_basic_set_compute_vertices",P,P)
    number=fun("isl_vertices_get_n_vertices",ct.c_int,P)
    gexp=fun("isl_vertex_get_expr",P,P)
    text=fun("isl_multi_aff_to_str",P,P)
    freev=fun("isl_vertex_free",P,P)
    freea=fun("isl_multi_aff_free",P,P)
    libc=ct.CDLL(None);libc.free.argtypes=[P]
    ctx=alloc()
    nms=[f"x{i}" for i in range(15)]+["g"]
    con=[f"x{i} >= {2-(o>>i&1)}" for i in range(15)]+["g >= 7"]
    for c in sorted(C):
        if (o&c).bit_count()%2:
            con.append(" + ".join(f"x{i}" for i in range(15) if c>>i&1)+" >= g")
    s="{ ["+", ".join(nms)+"] : "+" and ".join(con)+" }"
    bs=read(ctx,s.encode()); assert bs
    t=time.monotonic(); vs=comp(bs);assert vs
    nv=number(vs)
    print("parity",o,"constraints",len(con),"exact vertex count",nv,
          "seconds",round(time.monotonic()-t,3),flush=True)
    cbtype=ct.CFUNCTYPE(ct.c_int,P,P)
    @cbtype
    def show(v,user):
        a=gexp(v);st=text(a)
        if show.n<limit:print("  ",ct.string_at(st).decode(),flush=True)
        show.n+=1;libc.free(st);freea(a);freev(v)
        return 0
    show.n=0
    each=fun("isl_vertices_foreach_vertex",ct.c_int,P,cbtype,P)
    assert each(vs,show,None)==0 and show.n==nv
if libs["isl"]:
    for o,timeout in [(0,3),(1,12),(31,20),(32767,40),(32326,25)]:
        p=mp.Process(target=pilot,args=(o,2));p.start();p.join(timeout)
        if p.is_alive():
            p.terminate();p.join();print("parity",o,"exceeded",timeout,"seconds",flush=True)
        elif p.exitcode:
            print("parity",o,"worker exit",p.exitcode,flush=True)
```
