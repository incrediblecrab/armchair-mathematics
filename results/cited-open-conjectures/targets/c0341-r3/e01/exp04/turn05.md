```python
from itertools import product, combinations
from collections import Counter
from fractions import Fraction
import ctypes as ct
import ctypes.util
import numpy as np
import networkx as nx
from scipy.optimize import linprog

# Symbolic unit-square bands. Write p_even=a+t_even, p_odd=b-t_odd,
# k=a+b. Adjacent sums are k+e_i, e_i in {0,1}.
widths = Counter()
for e in product(range(2), repeat=8):
    t = [0]
    for i, v in enumerate(e):
        t.append(t[-1] + (v if i%2 else -v))
    if t[-1]: continue
    A, B = -min(t), max(t)
    widths[A+B] += 1
    # Precisely a>=A, b>=B is needed for all eight labels to lie in [0,k].
    assert A+B <= 2
print("Primitive k by cyclic band shape:", dict(sorted(widths.items())),
      "=> any band at k>2 can decrement all even or all odd labels,"
      " lifting back with two fresh alternating colors.", flush=True)

# Expand and color a nonpeelable k=4 two-cap example from the previous test.
k = 4
L = [(0,4),(1,4),(3,2),(3,1)]
r = (2,4,4,4)
sets = [sum(1<<j for j in c) for c in combinations(range(9),4)]
adj = {x:[y for y in sets if not x&y] for x in sets}
G, col = nx.Graph(), {}
def arm(u,v,length):
    layers = [{col[u]:None}]
    for _ in range(length):
        layers.append({y:x for x in layers[-1] for y in adj[x]})
    w = [col[v]]
    for layer in layers[:0:-1]:
        w.append(layer[w[-1]])
    assert w[-1]==col[u]
    cur = u
    for s in w[-2:0:-1]:
        a = len(col)
        col[a] = s
        G.add_edge(cur,a)
        cur = a
    G.add_edge(cur,v)
def lens(u,v,p):
    arm(u,v,2*p+1)
    arm(u,v,2*(5-p))
for side in range(2):
    def relabel(s):
        return s if not side else (s&15)<<4 | (s>>4)&15 | s&256
    for i,(a,b) in enumerate(zip((15,240,15,240),(240,23,51,113))):
        col[4*side+i] = relabel(a)
        col[8+4*side+i] = relabel(b)
for i in range(4):
    G.add_edge(i,4+i)
    for side in range(2):
        a,b = 4*side,8+4*side
        G.add_edge(a+i,a+(i+1)%4)
        lens(b+i,b+(i+1)%4,r[i])
        for j,p in enumerate(L[i]):
            lens(a+(i+j)%4,b+i,p)
assert all(s in sets for s in col.values()) and all(not col[u]&col[v] for u,v in G.edges)
D = nx.Graph()
for u,v in G.edges:
    for s in range(2): D.add_edge(2*u+s,2*v+1-s)
og = min(nx.shortest_path_length(D,2*i,2*i+1) for i in G)
print("Expanded two-cap certificate:",len(G),G.number_of_edges(),
      "planar",nx.check_planarity(G)[0],"odd girth",og,
      "verified (9:4) coloring on every edge",flush=True)

# Unbounded-k one-pair peel test for tubes. The integer variables are
# k, four rim p's, four primary spoke p's. A secondary spoke, if present,
# has p=k-primary+epsilon, epsilon in {0,1} by the inner unit edge.
I = np.eye(10,dtype=int)
K,one = I[0],I[-1]
def constraints(e):
    R,P = I[1:5],I[5:9]
    spokes = [[(i,P[i])] + ([] if e is None else [((i+1)%4,K-P[i]+e[i]*one)])
              for i in range(4)]
    raw = []
    for p in list(R)+[v for sp in spokes for _,v in sp]:
        raw.extend((p,K-p))
    def path(ps,delta):
        for par in product(range(2),repeat=len(ps)):
            if (delta+sum(par))%2==0: continue
            f = (delta-3)*one-2*K
            for z,p in zip(par,ps):
                f = f+(2*p+one if z else 2*(K+one-p))
            assert not (f%2).any()
            raw.append(f//2)
    path(R,0)
    # A shortest odd cycle missing the inner square is a lens or the rim.
    # Otherwise one outer excursion has the wrong parity relative to its
    # inner endpoints. Closing it along the inner square costs <= the rest
    # of the cycle (inner opposite vertices have no direct edge).
    for i in range(4):
        for d in range(4):
            j = (i+d)%4
            for u,p in spokes[i]:
                for v,q in spokes[j]:
                    if d==0 and u==v: continue
                    delta = min((v-u)%4,(u-v)%4)
                    path([p]+[R[(i+t)%4] for t in range(d)]+[q],delta)
    rows = {}
    for f in raw:
        a,c = tuple(map(int,f[:-1])),int(f[-1])
        if not any(a):
            assert c>=0
        else:
            rows[a] = min(rows.get(a,c),c)
    return [a+(c,) for a,c in rows.items()]

def simplify(rows):
    # Drop a row only after checking an exact nonnegative rational
    # combination of the other rows (including k>=4).
    rows = list(rows)
    for f in rows.copy():
        other = [g for g in rows if g!=f]+[tuple(K-4*one)]
        V = np.array(other)
        sol = linprog(f[:-1], A_ub=-V[:,:-1], b_ub=V[:,-1],
                      bounds=(None,None),method="highs")
        if not sol.success: continue
        terms = [(Fraction(float(-y)).limit_denominator(10000),g)
                 for y,g in zip(sol.ineqlin.marginals,other) if y!=0]
        if (all(y>=0 for y,_ in terms)
            and all(sum(y*g[j] for y,g in terms)==f[j] for j in range(9))
            and sum(y*g[-1] for y,g in terms)<=f[-1]):
            rows.remove(f)
    return rows

eps = sorted({min(e[j:]+e[:j] for j in range(4)) for e in product(range(2),repeat=4)})
cases = [(e,constraints(e)) for e in [None]+eps]
xs = np.array([(2,)+p+(1,) for p in product(range(3),repeat=8)],dtype=np.int16)
counts = []
for e,rs in cases:
    n = int(((xs@np.array(rs,dtype=np.int16).T)>=0).all(axis=1).sum())
    counts.append(n*(1 if e is None else len({e[j:]+e[:j] for j in range(4)})))
assert counts[0]==4110 and sum(counts[1:])==21975
print("Symbolic odd-girth inequalities cross-check at k=2:",counts[0],sum(counts[1:]),flush=True)

# Native Z3 is optional. No installation or network use.
libname = ctypes.util.find_library("z3")
if libname:
    lib = ct.CDLL(libname)
    def fun(name,ret,*args):
        f = getattr(lib,"Z3_"+name)
        f.restype,f.argtypes = ret,args
        return f
    ptr,st = ct.c_void_p,ct.c_char_p
    mkcfg,delcfg = fun("mk_config",ptr),fun("del_config",None,ptr)
    mkctx,delctx = fun("mk_context",ptr,ptr),fun("del_context",None,ptr)
    ev = fun("eval_smtlib2_string",st,ptr,st)
    var = ["k"]+["r%d"%i for i in range(4)]+["p%d"%i for i in range(4)]
    def num(n): return str(n) if n>=0 else "(- %d)"%-n
    def expr(f):
        terms = [v if a==1 else "(- %s)"%v if a==-1 else "(* %s %s)"%(num(a),v)
                 for v,a in zip(var,f) if a]
        return "(+ "+" ".join(terms+[num(f[-1])])+")"
    for e,rs in cases:
        rows = simplify(rs)
        lines = ["(set-option :timeout 31000)","(set-logic QF_LIA)"]
        lines += ["(declare-const %s Int)"%v for v in var]+["(assert (>= k 5))"]
        for i,f in enumerate(rows):
            lines += ["(define-fun f%d () Int %s)"%(i,expr(f)),"(assert (>= f%d 0))"%i]
        for b in product(range(2),repeat=4):
            shift = [1]+[int(b[i]==b[(i+1)%4]) for i in range(4)]+[int(b[i]==i%2) for i in range(4)]
            block = []
            for i,f in enumerate(rows):
                h = sum(a*t for a,t in zip(f,shift))
                if h>0: block.append("(<= f%d %d)"%(i,h-1))
            lines.append("(assert (or "+" ".join(block)+"))" if block else "(assert false)")
        cfg = mkcfg()
        ctx = mkctx(cfg)
        delcfg(cfg)
        result = ev(ctx,("\n".join(lines)+"\n(check-sat)").encode()).decode().strip()
        witness = ev(ctx,("(get-value ("+" ".join(var)+"))").encode()).decode() if result=="sat" else ""
        delctx(ctx)
        print("Unpeelable cap at ANY integer k>=5?",e,"rows",len(rs),"->",len(rows),
              result,witness,flush=True)
else:
    print("No native Z3; unbounded tube test not run.",flush=True)
```
