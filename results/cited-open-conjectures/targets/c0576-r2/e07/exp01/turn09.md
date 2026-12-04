```python
from itertools import combinations, permutations
from collections import Counter
from ctypes import CDLL, c_void_p, c_char_p
from ctypes.util import find_library
import networkx as nx

E = 255
def sub(x,y): return x & y == x
def mask(s): return sum(1 << (i-1) for i in s)
def lab(x): return ''.join(str(i+1) for i in range(8) if x >> i & 1)
lines = {mask((i,j,i^j)) for i,j in combinations(range(1,8),2)}
def rk(x): return x.bit_count()+min(3,(E^x).bit_count())-int((E^x) in lines)-3
cl = [x | sum(1<<i for i in range(8) if not x>>i&1 and rk(x|1<<i)==rk(x)) for x in range(256)]
F = [x for x in range(256) if cl[x]==x]
R = [x for x in F if rk(x)==3]
H = [x for x in F if rk(x)==4]
star = {r:[h for h in H if sub(r,h)] for r in R}
I = [(A,B,[x for x in F if A<x<B and sub(A,x) and sub(x,B)])
     for A,B in combinations(F,2) if sub(A,B)]
assert len(I)==1326
group = []
for u,v,w in permutations(range(1,8),3):
    if w==u^v: continue
    f=(0,u,v,u^v,w,u^w,v^w,u^v^w,8)
    group.append([mask(f[i+1] for i in range(8) if x>>i&1) for x in range(256)])
todo = {(r,s) for r,s in combinations(R,2) if cl[r|s]==E}
reps = []
while todo:
    p=min(todo); reps.append(p)
    todo -= {tuple(sorted(g[x] for x in p)) for g in group}

lib=CDLL(find_library("z3"))
def api(name,args,result):
    f=getattr(lib,name); f.argtypes=args; f.restype=result; return f
mkcfg=api("Z3_mk_config",[],c_void_p)
mkctx=api("Z3_mk_context",[c_void_p],c_void_p)
ev=api("Z3_eval_smtlib2_string",[c_void_p,c_char_p],c_char_p)
dcfg=api("Z3_del_config",[c_void_p],None)
dctx=api("Z3_del_context",[c_void_p],None)
def exact_smt(text):
    cfg=mkcfg(); ctx=mkctx(cfg); dcfg(cfg)
    try: return ev(ctx,text.encode()).decode().strip()
    finally: dctx(ctx)
def plus(xs):
    xs=list(xs)
    return '0' if not xs else xs[0] if len(xs)==1 else '(+ '+' '.join(xs)+')'

# Exact remaining (8,4,4,4) branches. Do not assume the light c's vanish:
# certify each zero from a two-flat cut or an explicitly found triple anchor.
for r,s in reps:
    reasons=Counter()
    for u in R:
        if u in (r,s): continue
        if cl[u|r]!=E or cl[u|s]!=E:
            reasons['coplanar']+=1  # 4+c_u <= height of their join <=4
            continue
        for A in F:
            gs=[cl[A|v] for v in (r,s,u)]
            if all(rk(A&v)<=2 for v in (r,s,u)) and all((g&j)==A for g,j in combinations(gs,2)):
                reasons['anchor']+=1  # 4+4+c_u <= 8-z(A) <= 8
                break
        else: raise AssertionError(('unproved zero',r,s,u))
    assert sum(reasons.values())==54
    fixed=set(star[r]+star[s]); other=[h for h in H if h not in fixed]
    z={x:'0' for x in F}; z[E]='8'; z[r]=z[s]='4'
    text=['(set-option :timeout 6000)','(set-logic QF_LIRA)']
    for h in H:
        if h in fixed: z[h]='4'; continue
        b=z[h]='b'+str(h)
        text += [f'(declare-const {b} Int)',f'(assert (and (<= 0 {b}) (<= {b} 4)))']
    # Post all 1326 interval witnesses, with rational masses grouped by atoms.
    for A,B,mid in I:
        if not mid:
            text.append(f'(assert (<= {z[A]} {z[B]}))')
            continue
        atoms=[j for j in mid if rk(j)==rk(A)+1]
        w={j:f'w{A}_{B}_{j}' for j in atoms}
        for v in w.values():
            text.extend([f'(declare-const {v} Real)',f'(assert (>= {v} 0))'])
        text.append(f'(assert (= {plus(w.values())} (- {z[B]} {z[A]})))')
        for x in mid:
            text.append(f'(assert (>= {plus(v for j,v in w.items() if sub(j,x))} (- {z[x]} {z[A]})))')
    # Exact line correction per heavy flat: V gains 256(k-5), Q gains k-13.
    # After including its k incident point costs these are -1280 and -13.
    N=plus(f'(ite (= {z[h]} 4) 1 0)' for h in other)
    costs=[]
    for h in other:
        b=z[h]; expr='0'
        for t in range(1,5): expr=f'(ite (= {b} {t}) {t**4} {expr})'
        costs.append(expr)
    text += [f'(define-fun N () Int {N})',f'(define-fun S () Int {plus(costs)})',
             '(define-fun V () Int (- 1536 S))','(define-fun Q () Int (- 9 N))',
             '(assert (>= V 1))','(assert (<= Q (- 1)))',
             # Redundant integer cut: each summand b^4 >= 256*[b=4].
             '(assert (>= S (* 256 N)))','(check-sat)']
    ans=exact_smt('\n'.join(text))
    print("a=8 h=4 pair",lab(r),lab(s),dict(reasons),"joint test",ans,flush=True)
    assert ans=='unsat'

# Independently audit the no-heavy h=4 slice, not covered by the heavy-pair runs.
# For a<8 any two selected 4's must intersect in rank three.
G=nx.Graph(); G.add_nodes_from(H)
G.add_edges_from((h,j) for h,j in combinations(H,2) if rk(h&j)==3)
cliques=list(nx.find_cliques(G))
print("hyperplane rank-three-intersection maximal cliques",Counter(map(len,cliques)))
for a,n in ((6,6),(7,16)):
    profiles={tuple(sorted(S)) for K in cliques if len(K)>=n for S in combinations(K,n)}
    cnt=Counter()
    for S in profiles:
        low={r:max([0]+[8-a for h,j in combinations(S,2) if (h&j)==r]) for r in R}
        if any(4*sum(h in S for h in star[r])>a+2*(len(star[r])-1) for r in R):
            cnt['[r,E]']+=1; continue
        if any(sum(low[r] for r in R if sub(p,r) and sub(r,h))>4
               for h in H for p in F if rk(p)==2 and sub(p,h)):
            cnt['[p,H]']+=1; continue
        cnt['unresolved']+=1
    print("no heavy, h=4, a",a,"required four-heights",n,"cliques",len(profiles),dict(cnt))
# At a=8 a negative needs 36 four-heights. The seven Fano lines have
# disjoint five-hyperplane stars. Each star of five needs a non-four:
# 5*4 > 8+(5-1)*2 on [r,E].
stars=[set(star[r]) for r in lines]
assert all(len(S)==5 for S in stars) and all(S.isdisjoint(T) for S,T in combinations(stars,2))
print("no heavy, a=8 h=4: exact four-height upper bound",len(H)-len(stars),"; Q lower bound",35-(len(H)-len(stars)))
```
