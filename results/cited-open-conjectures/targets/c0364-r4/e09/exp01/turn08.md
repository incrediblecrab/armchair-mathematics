```python
from collections import Counter
from ctypes import CDLL, c_void_p, c_char_p
from ctypes.util import find_library
from itertools import combinations, permutations, product, islice
from time import monotonic
import re
import numpy as np

# Before testing the three new rank-five directions in combination, check
# whether the generator list can be certified complete without a rank cutoff.
# All variables below are ORIGINAL eight-row LR tableau coordinates.
start = monotonic()
r = 8
seed = ((6,4,4,3,3,3,0,0),(6,6,3,3,3,1,1,0),(9,7,7,7,7,3,3,3))
known = [
    ((),(1,),(1,)), ((),(2,),(2,)), ((),(5,),(5,)), ((),(8,),(8,)),
    ((1,),(),(1,)), ((1,),(2,),(3,)), ((1,),(3,),(4,)), ((1,),(4,),(5,)),
    ((1,),(7,),(8,)), ((2,),(2,),(4,)), ((2,),(3,),(5,)), ((3,),(2,),(5,)),
    ((4,),(2,),(5,1)), ((5,),(),(5,)), ((6,),(),(6,)), ((6,),(2,),(7,1)),
    ((6,),(2,),(8,)), ((6,),(7,),(8,5)), ((6,1),(5,),(7,5)),
    ((6,1),(5,1),(8,5)), ((6,1),(6,),(8,5)), ((6,2),(5,),(8,5)),
    ((7,),(2,),(8,1)), ((7,1),(5,),(8,5)), ((8,),(),(8,)),
    ((5,),(7,2),(8,5,1)), ((6,),(6,2),(8,5,1)), ((6,),(7,2),(8,6,1)),
    ((6,1,1),(5,2),(8,5,2)), ((6,3),(5,),(8,5,1)),
    ((6,3,1),(5,3),(8,5,5)), ((6,4,1),(5,2),(8,5,5)),
    ((6,2),(5,2),(8,5,1,1)), ((6,3),(4,2),(8,5,1,1)),
    ((6,3),(5,2,2),(8,5,3,1,1)), ((6,6,3,1,1),(5,5,2),(8,8,5,5,3)),
    ((6,3),(7,5,2),(8,8,5,1,1)),
]
assert len(set(known)) == 37

def transpose(B):
    return tuple(tuple(sum(h > i for h in a) for i in range(r)) for a in B)

def add(B,C):
    return tuple(tuple(i+j for i,j in zip(x,y)) for x,y in zip(B,C))

ij = [(i,j) for i in range(r) for j in range(i+1)]
idx = {cell:r+k for k,cell in enumerate(ij)}
D = r+len(ij)

def tableaux(B):
    L,C,N = B
    if sum(L)+sum(C)!=sum(N) or any(max(x,y)>z for x,y,z in zip(*B)):
        return
    gap = tuple(x-y for x,y in zip(L,L[1:]+(0,)))
    T = [0]*len(ij)
    used = [0]*r
    def walk(i):
        if i==r:
            if tuple(used)==C:
                yield np.array(gap+tuple(T),dtype=np.int64)
            return
        need = N[i]-L[i]
        cap = [min(C[j]-used[j],used[j-1]-used[j] if j else need) for j in range(i+1)]
        tail = [0]*(i+2)
        for j in reversed(range(i+1)):
            tail[j]=tail[j+1]+cap[j]
        def fill(j,rem,room):
            if rem>tail[j]:
                return
            if j>i:
                if rem==0:
                    for h in range(i+1):
                        used[h]+=T[idx[i,h]-r]
                    yield from walk(i+1)
                    for h in range(i+1):
                        used[h]-=T[idx[i,h]-r]
                return
            for z in range(max(0,rem-tail[j+1]),min(room,cap[j],rem)+1):
                T[idx[i,j]-r]=z
                prev=T[idx[i-1,j]-r] if j<i else 0
                yield from fill(j+1,rem-z,room-z+prev)
        yield from fill(0,need,gap[i-1] if i else need)
    yield from walk(0)

I = np.eye(D,dtype=np.int64)
zero = np.zeros(D,dtype=np.int64)
def cell(i,j):
    return I[idx[i,j]] if (i,j) in idx else zero

# Gap and entry nonnegativity, column strictness, and lattice word.
normals = list(I)
for i,j in ij:
    if i:
        normals.append(I[i-1]+sum((cell(i-1,h) for h in range(j)),zero)
                       -sum((cell(i,h) for h in range(j+1)),zero))
    if j:
        normals.append(sum((cell(k,j-1) for k in range(i)),zero)
                       -sum((cell(k,j) for k in range(i+1)),zero))
A = np.array(normals)
H = len(A)
def boundary(w):
    l = tuple(sum(map(int,w[i:r])) for i in range(r))
    m = tuple(sum(int(w[idx[i,j]]) for i in range(j,r)) for j in range(r))
    v = tuple(l[i]+sum(int(w[idx[i,j]]) for j in range(i+1)) for i in range(r))
    return l,m,v

T0 = list(tableaux(seed))
assert len(T0)==3 and all(boundary(z)==seed and min(A@z)>=0 for z in T0)
seedtuples = {tuple(z) for z in T0}
allcuts = set()
def encode(z):
    return sum(1 << (j+H*h) for j in np.flatnonzero(z>0).tolist() for h in range(int(z[j])))
def decode(mask):
    c = Counter()
    while mask:
        v=mask & -mask
        c[(v.bit_length()-1)%H]+=1
        mask-=v
    return c
def cut_offset(w):
    if tuple(w) not in seedtuples:
        assert boundary(w)==seed
        s = encode(-(A@w))
        assert s
        allcuts.add(s)

for g in known:
    G=transpose(g)
    ts=list(islice(tableaux(G),2))
    assert len(ts)==1 and len(list(islice(tableaux(add(seed,G)),4)))==3
    a=A@ts[0]
    assert min(a)>=0
    allcuts.add(encode(a))

# Small exact fourth-tableau offsets provide valid cuts on EVERY possible
# generator, regardless of its rank. A pivot is just a signed array with
# zero row and content sums; it need not itself be a valid tableau.
for k in (2,3):
    for rr in combinations(range(r),k):
        for cc in combinations(range(r),k):
            assignments=[p for p in permutations(cc) if all(j<=i for i,j in zip(rr,p))]
            for p,q in combinations(assignments,2):
                if any(x==y for x,y in zip(p,q)):
                    continue
                v=zero.copy()
                for i,x,y in zip(rr,p,q):
                    v[idx[i,x]]+=1
                    v[idx[i,y]]-=1
                for t in T0:
                    cut_offset(t+v)
                    cut_offset(t-v)

def part(*xs):
    return tuple(x for x in xs if x)
small = {(part(p),part(q),(p+q,)) for p,q in product(range(r+1),repeat=2) if 0<p+q<=r}
for x,y,j in product(range(1,r+1),repeat=3):
    for s in range(r-x-y-j+1):
        for t in range(r-x-y-j-s+1):
            small.add((part(s+x+j,s),part(t+y+j,t),(s+t+x+y+j,s+t+j)))
for g in small:
    G=transpose(g)
    z=next(tableaux(G))
    for w in islice(tableaux(add(seed,G)),24):
        cut_offset(w-z)

def antichain(cuts):
    out=[]
    for s in sorted(cuts,key=lambda x:(x.bit_count(),x)):
        if not any((s&w)==w for w in out):
            out.append(s)
    return out
cuts=antichain(allcuts)
print("exact cuts before/after dominance reduction",len(allcuts),len(cuts),
      "setup seconds",round(monotonic()-start,2),flush=True)

path=find_library("z3")
print("exact integer solver",path,flush=True)
if not path:
    raise SystemExit
lib=CDLL(path)
ptr=c_void_p
def fn(name,rest,*args):
    f=getattr(lib,"Z3_"+name)
    f.restype,f.argtypes=rest,list(args)
    return f
mkcfg=fn("mk_config",ptr)
mkctx=fn("mk_context",ptr,ptr)
delcfg=fn("del_config",None,ptr)
delctx=fn("del_context",None,ptr)
ev=fn("eval_smtlib2_string",c_char_p,ptr,c_char_p)
def solver():
    cfg=mkcfg()
    ctx=mkctx(cfg)
    delcfg(cfg)
    def cmd(s):
        ans=ev(ctx,s.encode()).decode().strip()
        assert "error" not in ans,ans
        return ans
    cmd("(set-logic QF_LIA)(set-option :timeout 14000)")
    return ctx,cmd
def linear(row):
    terms=[]
    for i in np.flatnonzero(row).tolist():
        c=int(row[i])
        if c==1:
            terms.append("x%d"%i)
        elif c==-1:
            terms.append("(- x%d)"%i)
        else:
            terms.append("(* %d x%d)"%(c,i))
    if len(terms)==1:
        return terms[0]
    return "(+ %s)"%" ".join(terms) if terms else "0"
def setup(cmd):
    cmd("".join("(declare-const x%d Int)"%i for i in range(D))+
        "".join("(define-fun s%d () Int %s)"%(j,linear(row)) for j,row in enumerate(A)))
def clause(mask):
    terms=["(< s%d %d)"%(j,c) for j,c in decode(mask).items()]
    return "(assert (or %s))"%" ".join(terms)
def getvec(cmd):
    txt=cmd("(get-value (%s))"%" ".join("x%d"%i for i in range(D)))
    v={int(i):(-int(neg) if neg else int(pos)) for i,neg,pos in
       re.findall(r"\(x(\d+)\s+(?:\(-\s+(\d+)\)|(\d+))\)",txt)}
    assert len(v)==D and max(map(abs,v.values()))<10**9,txt
    return np.array([v[i] for i in range(D)],dtype=np.int64)

cg,gen=solver()
ce,extra=solver()
setup(gen)
setup(extra)
gen("".join("(assert (>= s%d 0))"%j for j in range(H))+
    "(define-fun n () Int (+ %s x%d))(assert (> n 0))"%(" ".join("x%d"%i for i in range(r)),idx[0,0])+
    "".join(map(clause,cuts)))
for i in range(r):
    extra("(assert (= x%d %d))"%(i,T0[0][i]))
    extra("(assert (= %s %d))"%(linear(sum((cell(i,j) for j in range(i+1)),zero)),seed[2][i]-seed[0][i]))
    extra("(assert (= %s %d))"%(linear(sum((cell(j,i) for j in range(i,r)),zero)),seed[1][i]))
for w in T0:
    extra("(assert (or %s))"%" ".join("(distinct x%d %d)"%(k,w[k]) for k in range(r,D)))

for step in range(600):
    if monotonic()-start>258:
        print("time limit, not a completeness certificate",flush=True)
        break
    ans=gen("(check-sat)")
    if ans!="sat":
        print("unbounded-rank residual generator search:",ans,"learned rounds",step,
              "seconds",round(monotonic()-start,2),flush=True)
        break
    g=getvec(gen)
    gs=A@g
    assert min(gs)>=0 and all(any(gs[j]<c for j,c in decode(m).items()) for m in cuts)
    B=boundary(g)
    learned=set()
    status=None
    for limit in sorted({1,2,int(max(gs))}):
        if limit>max(gs):
            continue
        extra("(push)"+"".join("(assert (>= s%d %d))"%(j,-min(int(u),limit)) for j,u in enumerate(gs)))
        for _ in range(6):
            status=extra("(check-sat)")
            if status!="sat":
                break
            w=getvec(extra)
            assert boundary(w)==seed and tuple(w) not in seedtuples and min(A@w+gs)>=0
            m=encode(-(A@w))
            assert m
            learned.add(m)
            # Seek an offset cutting out another region, not merely another point.
            extra("(assert (or %s))"%" ".join("(< s%d %d)"%(j,-z+1) for j,z in [])) if False else None
            extra("(assert (or %s))"%" ".join("(> s%d %d)"%(j,-z) for j,z in decode(m).items()))
        extra("(pop)")
        if learned:
            break
    if not learned:
        conj=tuple(tuple(sum(x>=j for x in a) for j in range(1,a[0]+1)) for a in B)
        print("residual direction with NO fourth base tableau" if status=="unsat" else "unresolved fourth-tableau query",
              "status",status,"central rank",B[2][0],"conjugate generator",conj,flush=True)
        break
    new=antichain(learned)
    gen("".join(map(clause,new)))
    if step<8 or (step+1)%25==0:
        print("round",step+1,"generator central rank",B[2][0],"valid new cuts",len(new),
              "seconds",round(monotonic()-start,2),flush=True)
delctx(ce)
delctx(cg)
```
