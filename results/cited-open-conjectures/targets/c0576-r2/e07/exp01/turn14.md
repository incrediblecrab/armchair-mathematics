```python
from itertools import combinations, permutations, product
from collections import Counter
from ctypes import CDLL, c_void_p, c_char_p
from ctypes.util import find_library
from math import comb
from time import monotonic
import networkx as nx

E=255
def sub(x,y): return x&y==x
def mask(s): return sum(1<<(i-1) for i in s)
def lab(x): return ''.join(str(i+1) for i in range(8) if x>>i&1)
lines={mask((i,j,i^j)) for i,j in combinations(range(1,8),2)}
def rk(x): return x.bit_count()+min(3,(E^x).bit_count())-int((E^x) in lines)-3
cl=[x|sum(1<<j for j in range(8) if not x>>j&1 and rk(x|1<<j)==rk(x)) for x in range(256)]
F=[x for x in range(256) if cl[x]==x]
R=[r for r in F if rk(r)==3]; H=[K for K in F if rk(K)==4]
star={r:frozenset(K for K in H if sub(r,K)) for r in R}
I=[(A,B,[x for x in F if A<x<B and sub(A,x) and sub(x,B)]) for A,B in combinations(F,2) if sub(A,B)]
assert len(I)==1326
group=[]
for u,v,w in permutations(range(1,8),3):
    if w==u^v: continue
    f=(0,u,v,u^v,w,u^w,v^w,u^v^w,8)
    group.append([mask(f[i+1] for i in range(8) if x>>i&1) for x in range(256)])
def orbitreps(a):
    todo={()}|{((r,t),) for r in R for t in (3,4)}
    todo.update(((r,t),(s,u)) for r,s in combinations(R,2) if cl[r|s]==E
                for t,u in product((3,4),repeat=2) if t+u<=a)
    while todo:
        s=min(todo);yield s
        todo-={tuple(sorted((g[r],t) for r,t in s)) for g in group}
def C(n,k):return comb(n,k) if n>=k else 0
G=nx.Graph();G.add_nodes_from(H)
G.add_edges_from((J,K) for J,K in combinations(H,2) if rk(J&K)==3)
S7={frozenset(s) for K in nx.find_cliques(G) for j in range(1,len(K)+1) for s in combinations(K,j)}

lib=CDLL(find_library("z3"))
def api(n,args,res):
    f=getattr(lib,n); f.argtypes=args; f.restype=res; return f
cfg=api("Z3_mk_config",[],c_void_p);ctx=api("Z3_mk_context",[c_void_p],c_void_p)
dcfg=api("Z3_del_config",[c_void_p],None);dctx=api("Z3_del_context",[c_void_p],None)
ev=api("Z3_eval_smtlib2_string",[c_void_p,c_char_p],c_char_p)
def solve(txt):
    c=cfg();k=ctx(c);dcfg(c)
    try:return ev(k,txt.encode()).decode().strip()
    finally:dctx(k)
def plus(xs):
    xs=list(map(str,xs))
    return '0' if not xs else xs[0] if len(xs)==1 else '(+ '+' '.join(xs)+')'
def le(x,y):return f'(assert (<= {x} {y}))'
def eq(x,y):return f'(assert (= {x} {y}))'
def dec(x,t):return f'(declare-const {x} {t})'
def named(x,expr):return [dec(x,'Int'),eq(x,expr)]
def sel(x,vals):
    ans=str(vals[-1])
    for t in reversed(range(len(vals)-1)):ans=f'(ite (= {x} {t}) {vals[t]} {ans})'
    return ans
def z(x):return 'a' if x==E else f'z{x}' if rk(x)>=3 else '0'
common=['(set-option :timeout 3000)','(set-logic QF_LIRA)',dec('a','Int')]
for x in R+H:common.extend((dec(z(x),'Int'),le(0,z(x)),le(z(x),4)))
common.append('(assert (or '+' '.join(f'(= {z(K)} 4)' for K in H)+'))')
for A,B,mid in I:
    if not mid:common.append(le(z(A),z(B)));continue
    atoms=[j for j in mid if rk(j)==rk(A)+1]
    w={j:f'w{A}_{B}_{j}' for j in atoms}
    for v in w.values():common.extend([dec(v,'Real'),le(0,v)])
    common.append(eq(plus(w.values()),f'(- {z(B)} {z(A)})'))
    for x in mid:common.append(le(f'(- {z(x)} {z(A)})',plus(v for j,v in w.items() if sub(j,x))))
for K in H:
    common+=named(f'p{K}',sel(z(K),[b**4 for b in range(5)]))
    common+=named(f'q{K}',f'(ite (= {z(K)} 4) 1 0)')
for r in R:
    k=len(star[r]);t=f't{r}'
    common+=named(t,f'(- (+ a (* {k-1} {z(r)})) {plus(z(K) for K in star[r])})')
    common.extend([le(0,t),le(t,f'(- a {z(r)})')])
    common+=named(f'v{r}',sel(z(r),[f'(- {(k-1)*c**4} (* {4*c**3} {t}))' for c in range(5)]))
    common+=named(f'l{r}',sel(z(r),[f'(- {C(c,3)+(k-1)*C(c,4)} (* {C(c,3)} {t}))' for c in range(5)]))
for name,prefix,fl in [('PS','p',H),('QS','q',H),('VL','v',R),('QL','l',R)]:
    common+=named(name,plus(prefix+str(x) for x in fl))
pref='\n'.join(common)+'\n'
beg=monotonic()
for a in (7,8):
    counts=Counter(); minima={};rejects=Counter()
    for ss in orbitreps(a):
        heavy=dict(ss);key=tuple(sorted(heavy.values()))
        text=[eq('a',a)]
        text.extend(eq(z(r),heavy[r]) if r in heavy else le(z(r),2) for r in R)
        text+=named('V',f'(+ (- {a**4} PS) VL)')+named('Q',f'(+ (- {C(a-1,4)} QS) QL)')
        text.extend([le(1,'V'),le('Q','(- 1)')])
        if a==7:
            free=set(H)-set().union(*(star[r] for r in heavy))
            forced=frozenset().union(*(star[r] for r,t in ss if t==4))
            maxN=-1
            q0=15-3*key.count(3)-9*key.count(4)
            for S in S7:
                if not forced<=S:continue
                N=len(S&free)
                if N<=maxN:continue
                if N>q0:
                    b={K:max([4*int(K in S)]+[t for r,t in ss if sub(r,K)]) for K in H}
                    c={r:heavy.get(r,0) for r in R}
                    for J,K in combinations(S,2):c[J&K]=max(c[J&K],1)
                    if any(sum(c[r] for r in R if sub(p,r) and sub(r,J))>4
                           for J in H for p in F if rk(p)==2 and sub(p,J)):
                        rejects['rank-two to hyperplane']+=1;continue
                    if any(sum(b[J] for J in star[r])>7+(len(star[r])-1)*heavy.get(r,2) for r in R):
                        rejects['rank-three to top']+=1;continue
                maxN=N
            text+=named('N',plus(f'q{K}' for K in free))
            text.extend([eq('Q',f'(- {q0} N)'),le('N',maxN)])
            bound=q0-maxN
            minima[key]=min(minima.get(key,bound),bound)
        else:
            def single(c,k):
                return ((k-1)*(c**4-256*C(c,4))-256*C(c,3)
                        +max(0,256*C(c,3)-4*c**3)*(8-c))
            upper=0
            for r in R:
                if r in heavy:cs=[heavy[r]]
                else:
                    cap=min([2]+[4-t for s,t in ss if cl[r|s]!=E])
                    if len(ss)==2 and all(cl[r|s]==E for s in heavy):cap=min(cap,8-sum(key))
                    cs=range(cap+1)
                upper+=max(single(c,len(star[r])) for c in cs)
            text.extend([le('(* 256 QS)','PS'),le('(- VL (* 256 QL))',upper)])
            bound=8**4-256*C(7,4)+upper
            minima[key]=max(minima.get(key,bound),bound)
        ans=solve(pref+'\n'.join(text+['(check-sat)']))
        counts[key,ans]+=1
    print("a,h",a,4,"joint all-interval results",dict(counts),
          "Q lower bounds" if a==7 else "V-256Q upper bounds",minima,
          "clique removals",dict(rejects),"seconds",round(monotonic()-beg,2),flush=True)
    assert all(ans=='unsat' for key,ans in counts)
```
