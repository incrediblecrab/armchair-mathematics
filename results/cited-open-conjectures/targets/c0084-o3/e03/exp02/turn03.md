```python
import ctypes as C
from ctypes.util import find_library
from itertools import product

lib = C.CDLL(find_library("isl"))
P, S = C.c_void_p, C.c_char_p
def bind(name, args, result=P):
    f = getattr(lib, "isl_"+name)
    f.argtypes, f.restype = args, result
    return f
ctx = bind("ctx_alloc", [])()
def reader(name):
    f = bind(name+"_read_from_str",[P,S])
    def read(text):
        obj = f(ctx,text.encode())
        if not obj:
            raise ValueError(text)
        return obj
    return read
st, mp, pw = map(reader,("set","map","pw_aff"))
sc = bind("set_copy",[P])
mc = bind("map_copy",[P])
inter = bind("set_intersect",[P,P])
union = bind("set_union",[P,P])
minus = bind("set_subtract",[P,P])
coal = bind("set_coalesce",[P])
apply = bind("set_apply",[P,P])
lift = bind("set_add_dims",[P,C.c_int,C.c_uint])
empty = bind("set_is_empty",[P],C.c_int)
sstr = bind("set_to_str",[P],S)
pstr = bind("pw_aff_to_str",[P],S)
pdom = bind("pw_aff_intersect_domain",[P,P])
msmall = bind("map_dim_min",[P,C.c_int])
mbig = bind("map_dim_max",[P,C.c_int])
sbig = bind("set_dim_max",[P,C.c_int])
psub = bind("pw_aff_sub",[P,P])
padd = bind("pw_aff_add",[P,P])
pc = bind("pw_aff_coalesce",[P])
zero = bind("pw_aff_zero_set",[P])

# In the coordinates g((2,1)+8(i,j)), g a finite signed permutation,
# the eight certified octagons become the same polygon P_n.
def polygon(i,j):
    return (f"-2*n <= ({i}) <= 2*n-1 and -2*n <= ({j}) <= 2*n-1 and "
            f"-3*n <= ({i})+({j}) <= 3*n-1 and -3*n <= ({i})-({j}) <= 3*n")
I = st("[n] -> { [i,j] : n>=1 and "+polygon("i","j")+" }")
# Four nonempty integer chords, with one reflection per chord point,
# including one (distinct finite-part change) per direction at k=0.
q = pdom(pw("[n] -> { [i,j] -> [(4-10*n-2)] }"),sc(I))
D = [(1,0),(0,1),(1,1),(1,-1)]
for a,b in D:
    i,j = ("i+k" if a else "i"), {0:"j",1:"j+k",-1:"j-k"}[b]
    f = mp("[n] -> { [i,j] -> [k] : n>=1 and "+polygon("i","j")+
           " and "+polygon(i,j)+" }")
    q = pc(padd(q,psub(mbig(mc(f),0),msmall(f,0))))
Z = coal(zero(q))
Pos = coal(minus(sc(I),sc(Z)))
print("Zero translations, all n:",sstr(Z).decode(),flush=True)

# Independently orient the edges using Coxeter length, not a side-of-mirror test.
G = [(a*s,b*t) for a,b in ((1,2),(2,1)) for s,t in product((-1,1),repeat=2)]
def compose(g,h):
    return tuple((1 if a>0 else -1)*h[abs(a)-1] for a in g)
def length_graph(g):
    i,j = [("i" if abs(a)==1 else "j") if a>0 else
           ("-i" if abs(a)==1 else "-j") for a in g]
    a,b = [(1 if k>0 else -1)*(3-abs(k)) for k in g]
    forms = [f"2*({i})+({a//4})",f"2*({j})+({b//4})",
             f"({i})+({j})+({(a+b)//8})",f"({i})-({j})+({(a-b)//8})"]
    absvals = [f"(h{k}=({f}) or h{k}=-({f})) and h{k}>=0" for k,f in enumerate(forms)]
    return st("[n] -> { [i,j,l] : exists (h0,h1,h2,h3 : "+
              " and ".join(absvals)+" and l=h0+h1+h2+h3) }")
Zg, Pg = {},{}
for g in G:
    L = length_graph(g)
    Zg[g] = inter(lift(sc(Z),3,1),sc(L))
    Pg[g] = inter(lift(sc(Pos),3,1),L)
ref = [(-1,2),(1,-2),(-2,-1),(2,1)]
inv = ["v=j","u=i","u-v=i-j","u+v=i+j"]
answers = []
heights = st("[n] -> { [h] : false }")
for g in G:
    heights = coal(union(heights,apply(sc(Zg[g]),mp(
        "[n] -> { [i,j,l] -> [h] : h=10*n+2-l }"))))
    for h,c in zip(ref,inv):
        candidates = apply(sc(Zg[g]),mp(
            "[n] -> { [i,j,l] -> [u,v,m] : m>l and "+c+" }"))
        status = empty(inter(candidates,sc(Pg[compose(g,h)])))
        assert status in (0,1)
        answers.append(status)
print("Length-oriented zero-to-positive relations empty:",sum(answers),"/",len(answers))
print("Exact maximum height of a zero base:",pstr(pc(sbig(heights,0))).decode())
```
